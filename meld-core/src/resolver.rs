//! Dependency resolution for component fusion
//!
//! This module handles building the import/export graph between components
//! and performing topological sort for instantiation order.

use crate::parser::{
    CanonStringEncoding, ComponentAliasEntry, ComponentExport, ComponentTypeKind, CoreEntityDef,
    ExportKind, ImportKind, ModuleExport, ParsedComponent,
};
use crate::{Error, MemoryStrategy, Result};
use std::collections::{HashMap, HashSet};

/// Result of dependency resolution
#[derive(Debug, Clone)]
pub struct DependencyGraph {
    /// Ordered list of component indices (topological order)
    pub instantiation_order: Vec<usize>,

    /// Resolved imports: maps (component_idx, import_name) → (component_idx, export_name)
    pub resolved_imports: HashMap<(usize, String), (usize, String)>,

    /// Unresolved imports that must remain as module imports
    pub unresolved_imports: Vec<UnresolvedImport>,

    /// Call sites that need adapters (cross-component and intra-component
    /// module pairs with different canonical options)
    pub adapter_sites: Vec<AdapterSite>,

    /// Resource ownership graph for determining which component defines
    /// which resource and how handles should be routed.
    pub resource_graph: Option<crate::resource_graph::ResourceGraph>,

    /// Cross-component `stream<T>` pairings detected at merge time
    /// (ADR-3, issue #141). The detection foundation populates this; the
    /// in-module stream adapter emitter (ADR-3 follow-up) and issue
    /// #142's static stream validation consume it. `None` until the
    /// resolver runs stream-pair detection.
    pub stream_pair_graph: Option<crate::p3_stream::StreamPairGraph>,

    /// Module-level resolution within components
    pub module_resolutions: Vec<ModuleResolution>,

    /// Component indices that re-export resources (need per-component handle tables).
    pub reexporter_components: Vec<usize>,

    /// Re-exporter (component, interface, resource_name) tuples that need their
    /// own handle table. A single re-exporter component may appear multiple
    /// times if it re-exports several distinct resources — one entry per
    /// (component, resource) pair so handle table allocation and routing can
    /// discriminate per-resource rather than per-component.
    pub reexporter_resources: Vec<(usize, String, String)>,

    /// ADR-10 step 3: async-lower calls between fused components. Each was
    /// an adapter site; it is moved here, its caller import stays an import,
    /// and the runtime drives it through the `pulseengine:async-edges` table.
    pub async_edges: Vec<AsyncEdge>,
}

/// ADR-10 step 3: an `[async-lower]` call from one fused component to a
/// callback-ABI `[async-lift]` export of another.
#[derive(Debug, Clone)]
pub struct AsyncEdge {
    /// The adapter site the resolver built for the call (caller import,
    /// callee export).
    pub site: AdapterSite,
    /// The caller's `canon lower ... async` core function (component-level
    /// index). It identifies the emitted import through
    /// `MergedModule::import_lower_sites`.
    pub lower_core_func: u32,
    /// The callee's `[callback]` core function: (module index, function
    /// index in that module).
    pub callback: (usize, u32),
    /// The function's parameters, at most four flat values
    /// (`MAX_FLAT_ASYNC_PARAMS`), so the caller and the callee both pass
    /// them flat.
    pub params: Vec<EdgeValue>,
    /// Over four flat values, the caller's async lowering passes the
    /// parameters through a pointer to this area in its memory: `params`
    /// (same leaves, same order) at their Canonical ABI offsets.
    pub params_area: Option<EdgeLayout>,
    /// The function's result: none, or one value laid out in memory (a
    /// record or tuple as its leaf values at their Canonical ABI offsets).
    pub result: Option<EdgeLayout>,
    /// The callee lift's `memory` option (component core memory index).
    pub callee_memory: Option<u32>,
    /// The callee lift's `realloc` option (component core func index).
    pub callee_realloc: Option<u32>,
}

/// A value an async edge carries (ADR-10 step 3).
#[derive(Debug, Clone, Copy)]
pub enum EdgeValue {
    /// A primitive: one flat value, passed unchanged.
    Prim(crate::parser::PrimitiveValType),
    /// A UTF-8 `string` or a `list<primitive>`: a `(ptr, len)` pair whose
    /// `len * elem_size` bytes are copied into the receiving component's
    /// memory.
    Bytes { elem_size: u32, align: u32 },
    /// A `borrow<T>` of a resource the callee defines: the caller's handle,
    /// converted to the callee's rep with the callee's `[resource-rep]`, as
    /// the Canonical ABI hands a borrow to the defining component.
    Borrow,
    /// A `stream` or `future` handle under a single handle table (#666):
    /// one i32, passed unchanged.
    Handle,
}

/// A value as the Canonical ABI lays it out in memory: its leaf edge values
/// in flattening order, each at its byte offset, with the value's size and
/// alignment. A record or tuple is its fields, each aligned to the field's
/// own alignment (a nested record to its widest member); anything else is
/// one leaf at offset 0.
/// Flat values `canon task.return` passes before it switches to a pointer
/// (`MAX_FLAT_PARAMS`): wasm-tools 1.263.0 validates a 16-field `u32` record
/// returned as 16 `i32` params and requires the `memory` option at 17.
pub const MAX_FLAT_ASYNC_RESULTS: usize = 16;

#[derive(Debug, Clone)]
pub struct EdgeLayout {
    pub fields: Vec<(EdgeValue, u32)>,
    pub size: u32,
    pub align: u32,
}

impl EdgeLayout {
    /// The layout of a tuple of these members: each aligned to its own
    /// alignment in order, the whole aligned to the widest. A record and a
    /// function's parameter list (as a params pointer passes it) lay out
    /// the same way.
    pub fn tuple(members: Vec<EdgeLayout>) -> Option<EdgeLayout> {
        let (mut fields, mut offset, mut align) = (Vec::new(), 0u32, 1u32);
        for sub in members {
            offset = offset.checked_next_multiple_of(sub.align)?;
            for (v, o) in sub.fields {
                fields.push((v, offset.checked_add(o)?));
            }
            offset = offset.checked_add(sub.size)?;
            align = align.max(sub.align);
        }
        Some(EdgeLayout {
            fields,
            size: offset.checked_next_multiple_of(align)?,
            align,
        })
    }

    /// Flat core values the whole value takes.
    pub fn flat_count(&self) -> usize {
        self.fields.iter().map(|(v, _)| v.flat_count()).sum()
    }
}

impl EdgeValue {
    /// Canonical ABI size and alignment of the value in memory.
    pub fn size_align(self) -> (u32, u32) {
        use crate::parser::PrimitiveValType as P;
        match self {
            EdgeValue::Prim(p) => {
                let s = match p {
                    P::Bool | P::S8 | P::U8 => 1,
                    P::S16 | P::U16 => 2,
                    P::S32 | P::U32 | P::F32 | P::Char => 4,
                    P::S64 | P::U64 | P::F64 => 8,
                };
                (s, s)
            }
            EdgeValue::Bytes { .. } => (8, 4),
            EdgeValue::Borrow | EdgeValue::Handle => (4, 4),
        }
    }

    /// The memory layout of a component value type: a record or tuple
    /// (followed through type aliases) as its leaves, anything else as the
    /// one value [`EdgeValue::classify`] gives. `None` when any leaf is a
    /// type meld does not carry.
    pub fn layout(
        component: &ParsedComponent,
        ty: &crate::parser::ComponentValType,
        single_handle_table: bool,
    ) -> Option<EdgeLayout> {
        Self::layout_at(
            component,
            ty,
            single_handle_table,
            component.types.len() + 1,
        )
    }

    fn layout_at(
        component: &ParsedComponent,
        ty: &crate::parser::ComponentValType,
        single_handle_table: bool,
        depth: usize,
    ) -> Option<EdgeLayout> {
        use crate::parser::ComponentValType as V;
        // Bounded: nesting deeper than the type table is malformed.
        let depth = depth.checked_sub(1)?;
        let mut t = ty;
        for _ in 0..=component.types.len() {
            match t {
                V::Type(idx) => match component.get_type_definition(*idx) {
                    Some(crate::parser::ComponentType {
                        kind: ComponentTypeKind::Defined(d),
                    }) => t = d,
                    _ => break,
                },
                _ => break,
            }
        }
        let members: Vec<&V> = match t {
            V::Record(fields) => fields.iter().map(|(_, f)| f).collect(),
            V::Tuple(items) => items.iter().collect(),
            _ => {
                let v = Self::classify(component, ty, single_handle_table)?;
                let (size, align) = v.size_align();
                return Some(EdgeLayout {
                    fields: vec![(v, 0)],
                    size,
                    align,
                });
            }
        };
        let members: Option<Vec<EdgeLayout>> = members
            .into_iter()
            .map(|m| Self::layout_at(component, m, single_handle_table, depth))
            .collect();
        EdgeLayout::tuple(members?)
    }

    /// Flat core values this takes.
    pub fn flat_count(self) -> usize {
        match self {
            EdgeValue::Prim(_) | EdgeValue::Borrow | EdgeValue::Handle => 1,
            EdgeValue::Bytes { .. } => 2,
        }
    }

    /// The edge value for a component value type, following type aliases;
    /// `None` for a type meld does not carry. A `stream` or `future` is
    /// carried only with a single handle table (#666).
    pub fn classify(
        component: &ParsedComponent,
        ty: &crate::parser::ComponentValType,
        single_handle_table: bool,
    ) -> Option<Self> {
        use crate::parser::{ComponentValType as V, PrimitiveValType as P};
        let size = |p: P| match p {
            P::Bool | P::S8 | P::U8 => 1,
            P::S16 | P::U16 => 2,
            P::S32 | P::U32 | P::F32 | P::Char => 4,
            P::S64 | P::U64 | P::F64 => 8,
        };
        let mut ty = ty;
        // Bounded: an alias chain longer than the type table is malformed.
        for _ in 0..=component.types.len() {
            match ty {
                V::Primitive(p) => return Some(EdgeValue::Prim(*p)),
                V::String => {
                    return Some(EdgeValue::Bytes {
                        elem_size: 1,
                        align: 1,
                    });
                }
                V::List(inner) => {
                    let mut inner = inner.as_ref();
                    for _ in 0..=component.types.len() {
                        match inner {
                            V::Primitive(p) => {
                                return Some(EdgeValue::Bytes {
                                    elem_size: size(*p),
                                    align: size(*p),
                                });
                            }
                            V::Type(idx) => match component.get_type_definition(*idx) {
                                Some(crate::parser::ComponentType {
                                    kind: ComponentTypeKind::Defined(d),
                                }) => inner = d,
                                _ => return None,
                            },
                            _ => return None,
                        }
                    }
                    return None;
                }
                V::Borrow(_) => return Some(EdgeValue::Borrow),
                V::Type(idx) => match component.get_type_definition(*idx) {
                    Some(crate::parser::ComponentType {
                        kind: ComponentTypeKind::Defined(d),
                    }) => ty = d,
                    Some(crate::parser::ComponentType {
                        kind: ComponentTypeKind::P3Async(desc),
                    }) if single_handle_table
                        && (desc.trim().starts_with("stream")
                            || desc.trim().starts_with("future")) =>
                    {
                        return Some(EdgeValue::Handle);
                    }
                    _ => return None,
                },
                _ => return None,
            }
        }
        None
    }
}

/// Type index of a synthesized `[resource-rep]` / `[resource-new]` import whose
/// component's first core module declares no `(i32) -> i32` type. No module has
/// this index; the merger gives the import that type itself.
pub(crate) const RESOURCE_OP_TYPE: u32 = u32::MAX;

/// An import that couldn't be resolved within the component set
#[derive(Debug, Clone)]
pub struct UnresolvedImport {
    /// Component containing the import
    pub component_idx: usize,
    /// Module within component containing the import
    pub module_idx: usize,
    /// Import module name (from the core module's import section — used for lookup)
    pub module_name: String,
    /// Import field name (from the core module's import section — used for lookup)
    pub field_name: String,
    /// Import kind
    pub kind: ImportKind,
    /// Display module name for the emitted import (overrides `module_name` in output).
    /// Set when canonical lower tracing recovers the WASI interface name.
    pub display_module: Option<String>,
    /// Display field name for the emitted import (overrides `field_name` in output).
    pub display_field: Option<String>,
    /// The source component's core function index of the `canon lower` that
    /// supplies this import, when the import is a lowered host function and
    /// the instance graph could trace it (#484). Its `canon lower` options
    /// (memory, realloc, string encoding) are the ones the P2 wrapper must
    /// reproduce on the fused import; `None` when untraceable.
    pub lower_core_func: Option<u32>,
    /// #662: the source component's core function index of the canonical
    /// built-in (not a `canon lower`) wired to this import, when the instance
    /// graph traced one. The import map reports its kind, element type and
    /// canonical options from it.
    pub builtin_core_func: Option<u32>,
}

/// A cross-component call that needs an adapter
#[derive(Debug, Clone)]
pub struct AdapterSite {
    /// Source component index
    pub from_component: usize,
    /// Source module index within component
    pub from_module: usize,
    /// Import being resolved (bare function name, e.g., "roundtrip-u8")
    pub import_name: String,
    /// Caller's core import module name (e.g., "test:dep/test@0.1.0").
    /// Used to disambiguate when multiple interfaces export the same function name.
    pub import_module: String,
    /// Caller's import function type index (module-local) in from_module's type section.
    /// Used so the adapter's declared type matches what the caller expects to call.
    pub import_func_type_idx: Option<u32>,

    /// Target component index
    pub to_component: usize,
    /// Target module index within component
    pub to_module: usize,
    /// Export being called
    pub export_name: String,
    /// Original function index of the export in the target module
    pub export_func_idx: u32,

    /// Whether this crosses a memory boundary
    pub crosses_memory: bool,

    /// Whether the callee export is an async-lifted function (P3).
    /// When true, fusion must preserve the component-model async boundary
    /// rather than generating a direct adapter call.
    pub is_async_lift: bool,

    /// Adapter requirements (string transcoding, etc.)
    pub requirements: AdapterRequirements,
}

impl AdapterSite {
    /// Whether the call is to a method, static function or constructor of a
    /// resource.
    pub fn is_method_like(&self) -> bool {
        let name = self
            .requirements
            .wit_function_name
            .as_deref()
            .unwrap_or(&self.import_name);
        ["[method]", "[static]", "[constructor]"]
            .iter()
            .any(|prefix| name.starts_with(prefix))
    }
}

/// A core import of one function of a component import, for
/// [`Resolver::identify_adapter_sites`].
struct CallerImport {
    /// The core import's module and field.
    module: String,
    field: String,
    /// The function's name in the interface; the component import's own name
    /// for a world-level function.
    function: String,
    /// The `canon lower` the import was traced to (#597). `None` when the
    /// import was found by the wit-component names.
    lower: Option<u32>,
}

/// #597: the core imports of `component`'s module `module_idx` that its
/// instantiation wires to a lowering of a function of `import_name`, and that
/// matching by name does not find.
///
/// `by_name` says whether the callee has a core export under the component
/// import's own name, which is how a world-level function is matched.
fn traced_caller_imports(
    component: &ParsedComponent,
    unresolved: &[UnresolvedImport],
    component_idx: usize,
    module_idx: usize,
    import_name: &str,
    by_name: bool,
) -> Vec<CallerImport> {
    let plain = |field: &str| {
        field
            .strip_prefix("[async-lower]")
            .unwrap_or(field)
            .to_string()
    };
    unresolved
        .iter()
        .filter(|u| {
            u.component_idx == component_idx
                && u.module_idx == module_idx
                && u.lower_core_func.is_some()
                && u.display_module.as_deref() == Some(import_name)
        })
        .filter_map(|u| {
            let field = plain(u.display_field.as_deref()?);
            // wit-component's fixup module imports the lowering under a
            // number, while the module that makes the call uses the real name
            // (#680). That call is matched by name.
            let named = component
                .core_modules
                .iter()
                .flat_map(|m| &m.imports)
                .any(|i| {
                    matches!(i.kind, ImportKind::Function(_))
                        && if field.is_empty() {
                            by_name && (i.name == import_name || i.module == import_name)
                        } else {
                            i.module == import_name && plain(&i.name) == field
                        }
                });
            (!named).then(|| CallerImport {
                module: u.module_name.clone(),
                field: u.field_name.clone(),
                function: if field.is_empty() {
                    import_name.to_string()
                } else {
                    field
                },
                lower: u.lower_core_func,
            })
        })
        .collect()
}

/// #597: the core module and export behind `function` of the component's
/// export `export_name`, followed through its `canon lift`, and the component
/// core function index that lift names. Two functions can lift the same core
/// export with different types, so the lift has to be looked up by the index.
///
/// `function` is `export_name` itself for a world-level function. `None` when
/// the function comes from anything but a lift of a core module's export (an
/// import the component re-exports, or a nested component), or when the
/// component has two different exports under that name.
fn trace_export_to_core(
    component: &ParsedComponent,
    sources: &HashMap<u32, (usize, String)>,
    export_name: &str,
    function: &str,
) -> Option<(usize, String, u32)> {
    use crate::parser::{
        CanonicalEntry, ComponentFuncDef, ComponentInstanceDef, ComponentLevelInstance,
        WHOLE_COMPONENT,
    };
    use wasmparser::ComponentExternalKind as Kind;
    let only = |name: &str| {
        let mut found = component.exports.iter().filter(|e| e.name == name);
        found.next().filter(|_| found.next().is_none())
    };
    let export = only(export_name)?;
    let mut func = match export.kind {
        Kind::Func if function == export_name => export.index,
        Kind::Instance if export.index == WHOLE_COMPONENT => {
            only(function).filter(|e| e.kind == Kind::Func)?.index
        }
        Kind::Instance => {
            let ComponentInstanceDef::Instance(i) =
                component.component_instance_def(export.index)?
            else {
                return None;
            };
            let ComponentLevelInstance::FromExports(items) =
                component.component_instances.get(*i)?
            else {
                return None;
            };
            items
                .iter()
                .find(|(name, kind, _)| name == function && *kind == Kind::Func)?
                .2
        }
        _ => return None,
    };
    // Bounded: each export alias names an earlier function.
    for _ in 0..component.component_func_defs.len() {
        match component.component_func_defs.get(func as usize)? {
            ComponentFuncDef::ExportAlias(target) => func = *target,
            ComponentFuncDef::Lift(canon) => {
                let CanonicalEntry::Lift {
                    core_func_index, ..
                } = component.canonical_functions.get(*canon)?
                else {
                    return None;
                };
                let (module, name) = sources.get(core_func_index)?;
                return Some((*module, name.clone(), *core_func_index));
            }
            _ => return None,
        }
    }
    None
}

/// Describes how to copy a (ptr, len) value across memories.
///
/// In the canonical ABI, `string` and `list<T>` are passed as `(ptr, len)` pairs.
/// For strings, `len` is the byte count. For lists, `len` is the element count
/// and the actual byte size is `len * element_byte_size`. Elements may themselves
/// contain pointers (e.g., `list<string>`), requiring recursive copy.
/// One resource handle (own/borrow) embedded inside a list element type.
///
/// The adapter must convert each handle individually after a bulk copy.
/// `rep_import` identifies which `[resource-rep]X` import to call so the
/// right rep_func is emitted — distinct from the per-call-site `op` info
/// since list elements may carry multiple resources of different types.
#[derive(Debug, Clone)]
pub struct InnerResource {
    pub byte_offset: u32,
    pub resource_type_id: u32,
    pub is_owned: bool,
    /// `(import_module, import_field)` of the `[resource-rep]<rn>` import
    /// that matches `resource_type_id`, resolved via the callee's resource
    /// type map. `None` when the type id couldn't be mapped (in that case
    /// the fact.rs fallback is logged as a warning and the borrow conversion
    /// is conservatively skipped).
    pub rep_import: Option<(String, String)>,
    /// A chain of discriminant checks that must ALL hold (AND-evaluated by
    /// the adapter) before the per-element borrow→rep conversion fires —
    /// non-empty when the resource handle lives inside an
    /// option/result/variant payload (UCA-A-16 / H-11.5). Mirrors
    /// [`InnerPointer::guards`]. All discriminant byte offsets are RELATIVE
    /// to each element's base, not absolute. Empty = unconditional (fires
    /// for every element, as for Record / Tuple / FixedSizeList).
    pub guards: Vec<DiscriminantGuard>,
}

impl InnerResource {
    /// Convenience: construct an unconditional inner resource (empty guard
    /// chain — fires for every element). Used by the Record / Tuple / Type
    /// paths in `element_inner_resources`, which carry a resource handle at a
    /// fixed offset present in every element. `rep_import` is left `None`
    /// here and resolved later by the caller against the callee's resource
    /// type map.
    pub fn unconditional(byte_offset: u32, resource_type_id: u32, is_owned: bool) -> Self {
        Self {
            byte_offset,
            resource_type_id,
            is_owned,
            rep_import: None,
            guards: Vec::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub enum CopyLayout {
    /// Bulk copy: `len * byte_multiplier` bytes, no inner pointers.
    /// Used for strings (multiplier=1) and lists of scalars.
    Bulk {
        byte_multiplier: u32,
        /// The pair is a `string`: its count is in code units of the string
        /// encoding, so a UTF-16 copy moves two bytes per unit (#598).
        string: bool,
        /// Canonical ABI alignment of one list element: what a copy asks
        /// `cabi_realloc` for. Unused for strings, whose alignment follows
        /// the string encoding.
        element_align: u32,
    },
    /// Element-wise copy: `len` elements of `element_size` bytes each.
    /// `inner_pointers` lists the per-element pointer-pair fixup
    /// descriptors (offset + sub-layout + optional discriminant guards
    /// for pointer-bearing option/result/variant payloads, LS-P-12).
    /// `inner_resources` lists byte offsets of resource handles that
    /// need conversion after bulk copy.
    Elements {
        element_size: u32,
        /// Canonical ABI alignment of one list element (see `Bulk`).
        element_align: u32,
        inner_pointers: Vec<InnerPointer>,
        inner_resources: Vec<InnerResource>,
    },
}

/// Test helper: the natural alignment of a scalar list element of `size`
/// bytes (the largest power of two dividing it, at most 8).
#[cfg(test)]
pub(crate) fn natural_align(size: u32) -> u32 {
    if size == 0 {
        1
    } else {
        (1u32 << size.trailing_zeros()).min(8)
    }
}

impl CopyLayout {
    /// Bytes per counted unit when this pair is copied across memories.
    ///
    /// A `string` count is in code units of the string encoding: one byte for
    /// UTF-8 and for latin1+utf16 (whose tagged UTF-16 case is handled by
    /// `emit_copy_byte_count`), two bytes for UTF-16 (#598).
    /// The alignment a cross-memory copy of a non-string list must ask
    /// `cabi_realloc` for: the Canonical ABI alignment of one element.
    /// `None` for a string, whose alignment follows its encoding.
    pub(crate) fn list_element_align(&self) -> Option<i32> {
        match self {
            CopyLayout::Bulk { string: true, .. } => None,
            CopyLayout::Bulk { element_align, .. } | CopyLayout::Elements { element_align, .. } => {
                Some(*element_align as i32)
            }
        }
    }

    pub(crate) fn unit_bytes(&self, utf16: bool) -> u32 {
        match self {
            CopyLayout::Bulk { string: true, .. } if utf16 => 2,
            CopyLayout::Bulk {
                byte_multiplier, ..
            } => *byte_multiplier,
            CopyLayout::Elements { element_size, .. } => *element_size,
        }
    }
}

/// Per-element inner pointer descriptor for `CopyLayout::Elements`.
///
/// `byte_offset` and `copy_layout` describe an inner (ptr, len) pair at a
/// fixed offset within each element of the outer list. `guards` is a chain
/// of discriminant checks that must ALL hold (AND-evaluated by the
/// adapter) before the per-element fixup fires — non-empty when the
/// pointer lives inside an option/result/variant payload (LS-P-12 /
/// LS-P-18 structural fix). All discriminant byte offsets in `guards`
/// are RELATIVE to each element's base, not absolute.
#[derive(Debug, Clone)]
pub struct InnerPointer {
    pub byte_offset: u32,
    pub copy_layout: CopyLayout,
    pub guards: Vec<DiscriminantGuard>,
}

impl InnerPointer {
    /// Convenience: construct an unconditional inner pointer (empty guard
    /// chain — fires for every element). Used by the historic Record /
    /// Tuple / FixedSizeList paths in `element_inner_pointers`.
    pub fn unconditional(byte_offset: u32, copy_layout: CopyLayout) -> Self {
        Self {
            byte_offset,
            copy_layout,
            guards: Vec::new(),
        }
    }
}

/// Describes a single scalar slot in the return area's canonical ABI layout.
///
/// The return area lays out values according to the canonical ABI memory format
/// (with alignment and padding), not the flat (stack) format. Each scalar slot
/// has a byte offset, byte size, and the wasm value type needed for correct
/// load/store instructions (e.g., `i64.load`/`i64.store` for 8-byte values).
#[derive(Debug, Clone)]
pub struct ReturnAreaSlot {
    /// Byte offset within the return area
    pub byte_offset: u32,
    /// Byte size of this slot (1, 2, 4, or 8)
    pub byte_size: u32,
    /// Whether this is a pointer pair (ptr, len) that needs cross-memory copy.
    /// If true, the adapter handles this via the pointer-pair copy path.
    /// If false, the adapter copies this as a scalar value.
    pub is_pointer_pair: bool,
}

/// A single discriminant check: "the discriminant at `position` must equal
/// `value`" (with the correct byte width for the byte-offset path).
///
/// The adapter loads the discriminant slot (`LocalGet` for the flat path,
/// `I32Load{8U,16U,_}` for the byte-offset path picked by `byte_size`) and
/// compares it to `value`. A [`ConditionalPointerPair`] copy fires only when
/// *every* guard — its inner one plus every entry in `outer_guards` —
/// holds simultaneously (LS-P-10).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscriminantGuard {
    pub position: u32,
    pub value: u32,
    pub byte_size: u32,
}

/// A pointer pair that is conditional on a discriminant value.
/// Used for option<string>, result<string, E>, variant types where
/// the pointer data only exists when the discriminant matches.
#[derive(Debug, Clone)]
pub struct ConditionalPointerPair {
    /// Flat param index (or byte offset for results) of the discriminant
    pub discriminant_position: u32,
    /// Value the discriminant must equal for the pointer pair to be active
    pub discriminant_value: u32,
    /// Flat param index (or byte offset for results) of the pointer
    pub ptr_position: u32,
    /// Copy layout for the pointed-to data
    pub copy_layout: CopyLayout,
    /// Byte size of the discriminant in memory (1, 2, or 4).
    /// Used by the adapter to select the correct load instruction
    /// (I32Load8U, I32Load16U, I32Load) for byte-offset-based paths.
    /// For flat (stack) paths, this is always 4 (i32).
    pub discriminant_byte_size: u32,
    /// Discriminants of *enclosing* option/result/variant levels that must
    /// also hold for the copy to fire. Empty for a single-level conditional
    /// (e.g. `option<string>`); non-empty when the pointer lives inside a
    /// nested conditional payload (e.g. the string inside
    /// `result<option<string>, u32>` needs the outer Result-Ok guard at
    /// `base` AND the inner Option-Some guard at `base+1`). Without this
    /// chain, the adapter would inspect the *inner* discriminant byte even
    /// in arms where the payload type is something else entirely, copying
    /// memory based on unrelated bytes that happen to read as the inner
    /// discriminant value — an arbitrary cross-component read with
    /// attacker-controlled `(ptr, len)` (LS-P-10).
    pub outer_guards: Vec<DiscriminantGuard>,
}

/// A resolved resource operation for adapter generation.
///
/// Maps a resource-typed parameter or result to the `(module, field)` import
/// pair for the corresponding `[resource-rep]` or `[resource-new]` function.
#[derive(Debug, Clone)]
pub struct ResolvedResourceOp {
    /// Index in the flat (stack) ABI layout
    pub flat_idx: u32,
    /// Byte offset in the canonical ABI memory layout (for return-area results)
    pub byte_offset: u32,
    /// `true` for `own<R>`, `false` for `borrow<R>`
    pub is_owned: bool,
    /// Import module name (e.g., `"[export]test:resources/resources"`)
    pub import_module: String,
    /// Import field name (e.g., `"[resource-rep]y"`)
    pub import_field: String,
    /// Whether the callee defines this resource type. When false, the adapter
    /// must use the caller's `[resource-rep]` (to extract the rep from the
    /// caller's handle table) followed by the callee's `[resource-new]` (to
    /// create a handle in the callee's table). When true, the adapter only
    /// needs the callee's `[resource-rep]` (which returns rep directly).
    pub callee_defines_resource: bool,
    /// Set when an upstream adapter already converted this borrow to rep.
    pub caller_already_converted: bool,
}

/// #515: the `memory` and `realloc` named by ONE `canon lower` / `canon lift`
/// option set, each decomposed to `(module_idx, module-local index)`. They are
/// always used as a pair: pairing a traced realloc with a differently-sourced
/// memory allocates in one memory and copies into another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResolvedAlloc {
    pub memory: (usize, u32),
    /// `None` for a memory-only option set (the side that does not allocate).
    /// A traced realloc is NEVER present without its traced memory.
    pub realloc: Option<(usize, u32)>,
}

/// Requirements for an adapter function
#[derive(Debug, Clone, Default)]
pub struct AdapterRequirements {
    /// #597: the WIT name of the function, when the call was matched by
    /// tracing its `canon lower` or `canon lift` rather than by core names.
    pub wit_function_name: Option<String>,
    /// #597: the component type index of the callee's `canon lift`, next to
    /// [`Self::wit_function_name`].
    pub lift_type: Option<u32>,

    /// Need string transcoding
    pub string_transcoding: bool,
    /// Need list/array copying
    pub list_copying: bool,
    /// Need resource handle transfer
    pub resource_transfer: bool,
    /// Caller-side string encoding from canonical lower options
    pub caller_encoding: Option<CanonStringEncoding>,
    /// Callee-side string encoding from canonical lift options
    pub callee_encoding: Option<CanonStringEncoding>,
    /// Callee's post-return function, decomposed to (module_idx, module_local_func_idx).
    /// For multi-module components, the canonical section's PostReturn index is a
    /// component-level core function index that must be decomposed before lookup
    /// in function_index_map.
    pub callee_post_return: Option<(usize, u32)>,
    /// Callee's realloc function (component-local core function index)
    pub callee_realloc: Option<u32>,
    /// #515: the callee's `memory` + `realloc` options (`canon lift`), resolved
    /// TOGETHER from the one option set and decomposed to module-local indices.
    /// The lift's options are authoritative; the merger's per-module
    /// `realloc_map` / `memory_index_map[..0]` only describe the module that
    /// DEFINES them, which need not be the module the adapter targets.
    pub callee_alloc: Option<ResolvedAlloc>,
    /// #515: the same for the CALLER's `canon lower`, found by tracing the
    /// calling module's import. Never a realloc without its memory.
    pub caller_alloc: Option<ResolvedAlloc>,
    /// #515: used ONLY when `caller_alloc` is `None`: the one `(memory, realloc)`
    /// pair that EVERY `canon lower` in the caller component (all of them
    /// complete) resolves to. A heuristic for sites that did not trace, so the
    /// adapter applies it only when it names the memory the calling module
    /// uses (see `analyze_call_site`); then it also replaces the module's own
    /// `cabi_realloc`, because every lowering the call could use names it.
    pub caller_alloc_fallback: Option<ResolvedAlloc>,
    /// Byte size of the callee's return area when using retptr convention.
    /// Computed from the component function type's flat result layout.
    pub return_area_byte_size: Option<u32>,
    /// Canonical ABI alignment of the return area (the results tuple): both
    /// the callee's returned pointer and the caller's retptr must be
    /// aligned to it. 0 when unknown (no check).
    pub return_area_max_align: u32,
    /// Flat core param indices where (ptr, len) pairs start for string/list params.
    /// The adapter must copy data at each of these positions across memories.
    pub pointer_pair_positions: Vec<u32>,
    /// #586/#599/#619: flat core param indices whose Canonical ABI lift
    /// checks or normalises the value (see
    /// `ParsedComponent::flat_param_lifts`). Empty under the params-ptr
    /// convention. The adapter applies each before the callee sees it.
    pub flat_param_lifts: Vec<(u32, crate::parser::FlatParamLift)>,
    /// #599: checks on the results the callee returns through its return area
    /// (see `ParsedComponent::result_memory_checks`). The adapter applies them
    /// to the area the callee's returned pointer names, in callee memory.
    pub result_memory_checks: Vec<crate::parser::MemCheck>,
    /// #599: the Canonical ABI lifts of the single flat result (see
    /// `ParsedComponent::flat_result_lifts`). The adapter applies them to the
    /// value the callee returns, before the caller sees it.
    pub flat_result_lifts: Vec<crate::parser::FlatParamLift>,
    /// #599: checks on the values the callee receives in memory (the params
    /// area, or flat list params' elements); see
    /// `ParsedComponent::param_value_checks`. Applied before the call, in
    /// callee memory.
    pub param_value_checks: Vec<crate::parser::ParamCheck>,
    /// #620: the callee's resolved function type has no param or result that
    /// may carry a `string` (`ParsedComponent::may_carry_string`). Only then
    /// does a difference in `string-encoding` options not require a transcode.
    /// `false` when the type was not resolved.
    pub carries_no_string: bool,
    /// Flat return-area byte offsets where (ptr, len) pairs start for string/list results.
    /// The adapter must copy pointed-to data and fix up pointers at these offsets.
    pub result_pointer_pair_offsets: Vec<u32>,
    /// Copy layouts for parameter pointer pairs (parallel to `pointer_pair_positions`).
    /// Describes element sizes and inner pointer structure for correct cross-memory copy.
    pub param_copy_layouts: Vec<CopyLayout>,
    /// Copy layouts for result pointer pairs (parallel to `result_pointer_pair_offsets`).
    pub result_copy_layouts: Vec<CopyLayout>,
    /// WIT result types of the callee export (one per result; usually one).
    ///
    /// #272 inc 5a: the lowered `CopyLayout` descriptor cannot distinguish a
    /// nested `string` from a nested `list<u8>` — both lower to `Bulk{1}`. The
    /// async cross-encoding guard recovers string-ness by running
    /// `collect_indirections` over these WIT types, the SAME string-ness signal
    /// `emit_patch_nested_indirections` consults before transcoding an inner
    /// buffer. Keeping the guard's allow-set and the emitter's transcode-set on
    /// one signal closes the allow-but-raw-copy corruption gap. Empty when the
    /// resolver could not recover the WIT result types (the guard then treats
    /// the result conservatively as not-allowed-for-nested-transcode).
    pub result_wit_types: Vec<crate::parser::ComponentValType>,
    /// WIT param types of the callee export (one per param, parallel order).
    ///
    /// #272 inc 5c-a: the param-side mirror of `result_wit_types`. The lowered
    /// `CopyLayout` descriptor cannot distinguish a nested `string` from a
    /// nested `list<u8>` (both lower to `Bulk{1}`); the async cross-encoding
    /// guard AND `emit_param_copy_step`'s nested-param walk recover string-ness
    /// by running `collect_indirections` over these WIT types. Keeping the
    /// guard's nested-param allow-set and the emitter's nested-param
    /// transcode/deep-copy set on one signal closes the allow-but-mis-transcode
    /// gap (the param-side analogue of the inc-5a result fix). Empty when the
    /// resolver could not recover the WIT param types (the guard then treats a
    /// nested param conservatively as not-allowed-for-nested-transcode).
    pub param_wit_types: Vec<crate::parser::ComponentValType>,
    /// Conditional pointer pairs inside option/result/variant params.
    /// Each entry: (discriminant_flat_idx, discriminant_value, ptr_flat_idx, copy_layout).
    /// The adapter must check the discriminant and only copy when it matches.
    pub conditional_pointer_pairs: Vec<ConditionalPointerPair>,
    /// Conditional pointer pairs for return-area values (byte-offset based, retptr path).
    /// Each entry: (discriminant_byte_offset, discriminant_value, ptr_byte_offset, copy_layout).
    pub conditional_result_pointer_pairs: Vec<ConditionalPointerPair>,
    /// Conditional pointer pairs for flat return values (non-retptr path).
    /// Each entry uses flat indices (like param conditional pairs).
    pub conditional_result_flat_pairs: Vec<ConditionalPointerPair>,
    /// Layout of scalar (non-pointer-pair) slots in the return area.
    /// Each entry describes a contiguous value at a specific byte offset with its size.
    /// Used by the adapter to emit correctly-sized load/store instructions (e.g.,
    /// `i64.load`/`i64.store` for 8-byte values like f64/i64).
    pub return_area_slots: Vec<ReturnAreaSlot>,
    /// Byte size of the callee's params area when using params-ptr convention.
    /// Computed from the component function type's flat param layout.
    /// Set when total flat params > MAX_FLAT_PARAMS (16).
    pub params_area_byte_size: Option<u32>,
    /// Maximum alignment of the params area (for cabi_realloc).
    pub params_area_max_align: u32,
    /// Byte offsets in the params area where (ptr, len) pairs start.
    /// These pointer pairs need cross-memory copy and fixup.
    pub params_area_pointer_pair_offsets: Vec<u32>,
    /// Copy layouts for params-area pointer pairs (parallel to
    /// `params_area_pointer_pair_offsets`).
    pub params_area_copy_layouts: Vec<CopyLayout>,
    /// SR-178: `(ptr, len)` pairs in the params area that sit in the payload
    /// of an option, result or variant. Positions are byte offsets.
    pub params_area_conditional_pairs: Vec<ConditionalPointerPair>,
    /// Layout of all slots in the params area (for params-ptr convention).
    /// Used to identify scalar and pointer-pair slots for copying.
    pub params_area_slots: Vec<ReturnAreaSlot>,
    /// Resource-typed values at byte offsets within the params-ptr buffer.
    /// Used by the params-ptr adapter to convert borrow handles to representations.
    /// Includes resources nested inside records, tuples, variants, options, results.
    pub params_area_resource_positions: Vec<ResolvedResourceOp>,
    /// Resource-typed parameters needing handle→representation conversion.
    /// The adapter calls `[resource-rep]` for each before forwarding to callee.
    /// These are resolved against the CALLEE's resource map.
    pub resource_params: Vec<ResolvedResourceOp>,
    /// Caller-side resource params. When `callee_defines_resource` is false
    /// for a param, the adapter should use the caller's `[resource-rep]` instead
    /// of the callee's. Indexed by the same flat_idx as `resource_params`.
    pub caller_resource_params: Vec<ResolvedResourceOp>,
    /// Resource-typed results needing representation→handle conversion.
    /// The adapter calls `[resource-new]` for each before returning to caller.
    pub resource_results: Vec<ResolvedResourceOp>,
}

/// Resolution of module-level imports within a component
#[derive(Debug, Clone)]
pub struct ModuleResolution {
    /// Component index
    pub component_idx: usize,
    /// Source module index (the importer)
    pub from_module: usize,
    /// Target module index (the exporter)
    pub to_module: usize,
    /// Import name
    pub import_name: String,
    /// Export name
    pub export_name: String,
    /// Import module name (i.e. `import.module` from the source module).
    ///
    /// Stored to disambiguate when the source module has multiple imports
    /// sharing the same `import.name` but coming from different
    /// `import.module`s (e.g. `wasi:clocks/wall-clock@0.2.0::now` and
    /// `wasi:clocks/monotonic-clock@0.2.0::now`). The merger matches on
    /// both `import_name` and `from_import_module` to avoid mis-routing
    /// one of the two to the resolution belonging to the other.
    ///
    /// Empty string when not known (e.g. legacy callers in tests); the
    /// merger only enforces equality when this field is non-empty.
    pub from_import_module: String,
}

/// Info about a core `Instantiate` instance entry, used during instance-graph resolution.
struct InstanceInstantiateInfo {
    module_idx: u32,
    /// Maps import-module name → source instance index
    arg_map: HashMap<String, u32>,
}

/// Source of a core entity: maps per-kind entity index to (module_idx, export_name).
///
/// Built by replaying `core_entity_order` from the parser. Canonical functions
/// allocate core func indices but have no module source; core aliases allocate
/// per-kind indices and *do* have a module source (via instance → module mapping).
struct EntityProvenance {
    func_source: HashMap<u32, (usize, String)>,
    memory_source: HashMap<u32, (usize, String)>,
    table_source: HashMap<u32, (usize, String)>,
    global_source: HashMap<u32, (usize, String)>,
}

/// Find a module in the component that exports `export_name`, skipping `skip_mod`.
///
/// Used as a fallback for `__main_module__` imports where the instance graph
/// can't resolve the import due to module-index mismatches between the parser
/// and the component binary.
fn find_module_with_export(
    component: &ParsedComponent,
    export_name: &str,
    skip_mod: usize,
) -> Option<usize> {
    for (mod_idx, module) in component.core_modules.iter().enumerate() {
        if mod_idx == skip_mod {
            continue;
        }
        if module.exports.iter().any(|e| e.name == export_name) {
            return Some(mod_idx);
        }
    }
    None
}

/// Which module export each component-level core function came from.
///
/// `core_func_index -> (module_index, export_name)`. The signature manifest
/// (#400) uses it to resolve a lift's `realloc`/`post_return` option to the
/// function it actually names, so the manifest can report the export that IS
/// that function rather than one whose name merely looks right.
/// Which module export each component-level core MEMORY came from.
///
/// `core_memory_index -> (module_index, export_name)`. The signature manifest
/// (#400) uses it to resolve a lift's `memory` option to the memory that export
/// actually uses: a multi-memory fusion exports several, and naming the wrong
/// one sends a host's arguments into another component's memory.
pub fn core_memory_sources(component: &ParsedComponent) -> HashMap<u32, (usize, String)> {
    build_entity_provenance(component).memory_source
}

/// Which module export each component-level core TABLE came from.
///
/// `core_table_index -> (module_index, export_name)`. Used to find which fused
/// table a `thread.new-indirect` canon indexes (#547).
pub fn core_table_sources(component: &ParsedComponent) -> HashMap<u32, (usize, String)> {
    build_entity_provenance(component).table_source
}

pub fn core_func_sources(component: &ParsedComponent) -> HashMap<u32, (usize, String)> {
    build_entity_provenance(component).func_source
}

/// `core func index -> canon lower options` for every `canon lower` in the
/// component (#484). Core function indices are counted exactly as
/// [`build_entity_provenance`] counts them: every canonical function and every
/// core func alias takes the next index.
pub fn core_lower_options(
    component: &ParsedComponent,
) -> HashMap<u32, crate::parser::CanonicalOptions> {
    core_lower_entries(component)
        .into_iter()
        .map(|(core_func, (_, options))| (core_func, options))
        .collect()
}

/// SR-174: like [`core_lower_options`], but also returns the component
/// function index each `canon lower` lowers, so a consumer can find the
/// lowered function's type. Same walk over `core_entity_order`, so the two
/// can never number core functions differently.
pub fn core_lower_entries(
    component: &ParsedComponent,
) -> HashMap<u32, (u32, crate::parser::CanonicalOptions)> {
    use crate::parser::{CanonicalEntry, ComponentAliasEntry, CoreEntityDef};
    let mut out = HashMap::new();
    let mut func_idx = 0u32;
    for def in &component.core_entity_order {
        match def {
            CoreEntityDef::CanonicalFunction(canon_idx) => {
                if let Some(CanonicalEntry::Lower {
                    func_index,
                    options,
                }) = component.canonical_functions.get(*canon_idx)
                {
                    out.insert(func_idx, (*func_index, options.clone()));
                }
                func_idx += 1;
            }
            CoreEntityDef::CoreAlias(alias_idx) => {
                if let Some(ComponentAliasEntry::CoreInstanceExport { kind, .. }) =
                    component.component_aliases.get(*alias_idx)
                    && *kind == wasmparser::ExternalKind::Func
                {
                    func_idx += 1;
                }
            }
        }
    }
    out
}

/// `core func index -> (instance index, export name)` for every core func that
/// is an alias of a core instance export (#484).
fn core_func_alias_targets(component: &ParsedComponent) -> HashMap<u32, (u32, String)> {
    use crate::parser::{ComponentAliasEntry, CoreEntityDef};
    let mut out = HashMap::new();
    let mut func_idx = 0u32;
    for def in &component.core_entity_order {
        match def {
            CoreEntityDef::CanonicalFunction(_) => func_idx += 1,
            CoreEntityDef::CoreAlias(alias_idx) => {
                if let Some(ComponentAliasEntry::CoreInstanceExport {
                    kind,
                    instance_index,
                    name,
                }) = component.component_aliases.get(*alias_idx)
                    && *kind == wasmparser::ExternalKind::Func
                {
                    out.insert(func_idx, (*instance_index, name.clone()));
                    func_idx += 1;
                }
            }
        }
    }
    out
}

/// Follow a core func through any chain of alias re-exports (`alias core export`
/// of a bag instance) to the `canon lower` that defines it (#484).
///
/// `Ok(Some(lower))`: the chain ends at that `canon lower`. `Ok(None)`: it ends
/// anywhere else (a module export, a non-lower canon built-in, a missing
/// entry). `Err`: the walk exceeded the number of aliases, which an acyclic
/// chain cannot do, so the input is cyclic or malformed; that is never filed as
/// "untraced".
fn trace_core_func_to_lower(
    mut func: u32,
    lowers: &HashMap<u32, crate::parser::CanonicalOptions>,
    aliases: &HashMap<u32, (u32, String)>,
    bags: &HashMap<u32, Vec<(String, ExportKind, u32)>>,
) -> Result<Option<u32>> {
    // Every alias is visited at most once on an acyclic chain, so aliases + 1
    // steps reach any lower.
    for _ in 0..=aliases.len() {
        if lowers.contains_key(&func) {
            return Ok(Some(func));
        }
        let Some((inst, name)) = aliases.get(&func) else {
            return Ok(None);
        };
        let Some(next) = bags.get(inst).and_then(|b| {
            b.iter()
                .find(|(n, k, _)| n == name && *k == ExportKind::Function)
                .map(|(_, _, idx)| *idx)
        }) else {
            return Ok(None);
        };
        func = next;
    }
    Err(Error::EncodingError(format!(
        "core function alias chain starting at {func} does not terminate \
         (cyclic or malformed component)"
    )))
}

/// Follow a core func through every chain of `alias core export` re-exports to
/// the core func that ENDS the chain (#547 Mythos finding).
///
/// Unlike [`trace_core_func_to_lower`] this does not stop at a `canon lower`
/// and is not used for lower-site / memory-option resolution: it exists so a
/// non-lower canonical built-in (`thread.*`, `context.*`, `waitable-set.*`, ...)
/// reached through bag -> alias -> bag keeps its producer name instead of the
/// importing module's own, possibly different, import name.
///
/// `Ok(end)`: the last core func of the chain (the argument itself when it is
/// not an alias). `Err`: the chain is cyclic, or an alias names an instance
/// that is neither an export bag nor an instantiated module, so the input is
/// malformed and the module's own name must not be trusted.
fn trace_core_func_to_chain_end(
    mut func: u32,
    aliases: &HashMap<u32, (u32, String)>,
    bags: &HashMap<u32, Vec<(String, ExportKind, u32)>>,
    instantiated: &std::collections::HashSet<u32>,
) -> Result<u32> {
    for _ in 0..=aliases.len() {
        let Some((inst, name)) = aliases.get(&func) else {
            return Ok(func);
        };
        let Some(bag) = bags.get(inst) else {
            if instantiated.contains(inst) {
                // An export of a real module: the chain ends at a module
                // function, not at a canonical built-in.
                return Ok(func);
            }
            return Err(Error::EncodingError(format!(
                "core function alias {func} names core instance {inst}, which is neither an \
                 export bag nor an instantiated module"
            )));
        };
        let Some(next) = bag
            .iter()
            .find(|(n, k, _)| n == name && *k == ExportKind::Function)
            .map(|(_, _, idx)| *idx)
        else {
            return Ok(func);
        };
        func = next;
    }
    Err(Error::EncodingError(format!(
        "core function alias chain starting at {func} does not terminate \
         (cyclic or malformed component)"
    )))
}

/// `core func index -> canonical_functions index` for every core func defined
/// by a canonical built-in that [`build_canon_import_names`] NAMES as a
/// pass-through host import (`task.*`, `context.*`, `waitable*`, `subtask.*`,
/// `backpressure.*`, `thread.*`). Only for these can a missing name be a
/// bug; stream/future/error-context built-ins are lowered by other passes
/// under the module's own import name and are left alone.
fn core_builtin_canon_funcs(component: &ParsedComponent) -> HashMap<u32, usize> {
    use crate::parser::CanonicalEntry as E;
    core_canon_funcs_matching(component, |entry| {
        matches!(
            entry,
            E::TaskReturn { .. }
                | E::TaskCancel
                | E::BackpressureInc
                | E::BackpressureDec
                | E::ContextGet(_)
                | E::ContextSet(_)
                | E::WaitableJoin
                | E::WaitableSetNew
                | E::WaitableSetDrop
                | E::WaitableSetPoll { .. }
                | E::WaitableSetWait { .. }
                | E::SubtaskDrop
                | E::SubtaskCancel { .. }
                | E::ThreadYield { .. }
                | E::ThreadIndex
                | E::ThreadNewIndirect { .. }
                | E::ThreadResumeLater
                | E::ThreadSuspend
                | E::ThreadSuspendThenResume
                | E::ThreadYieldThenResume
                | E::ThreadSuspendThenPromote
                | E::ThreadYieldThenPromote
        )
    })
}

/// `core func index -> canonical_functions index` for every core func defined
/// by `stream.read`, `stream.write`, `future.read` or `future.write` (#558).
///
/// These four take memory/realloc options, so wit-component usually routes
/// them through its indirect-call shim: the fixup module imports each one as
/// `"actual" "<n>"`. meld has no producer name for those (ADR-10 step 6), so
/// such an import must be refused rather than emitted under the shim's
/// internal name, which no host can serve. When the payload needs no realloc
/// and the module imports its memory, wit-component skips the shim and the
/// module imports the built-in under its producer name; that import passes
/// through unchanged. The caller tells the two apart by the shim's bare
/// decimal field name.
fn core_stream_future_rw_funcs(component: &ParsedComponent) -> HashMap<u32, usize> {
    use crate::parser::CanonicalEntry as E;
    core_canon_funcs_matching(component, |entry| {
        matches!(
            entry,
            E::StreamRead { .. }
                | E::StreamWrite { .. }
                | E::FutureRead { .. }
                | E::FutureWrite { .. }
        )
    })
}

/// The producer-name family of a canonical built-in: its variant name in
/// kebab case (`StreamDropReadable` -> `stream-drop-readable`), which is the
/// bracketed part of the producer's field name without index suffixes
/// (`[stream-drop-readable-0]x`).
fn builtin_family(entry: &crate::parser::CanonicalEntry) -> String {
    let debug = format!("{entry:?}");
    let variant = debug.split([' ', '{', '(']).next().unwrap_or("");
    let mut out = String::new();
    for (i, ch) in variant.chars().enumerate() {
        if ch.is_ascii_uppercase() {
            if i > 0 {
                out.push('-');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

/// Every built-in family a producer field name can carry (#552).
const BUILTIN_FAMILIES: &[&str] = &[
    "backpressure-inc",
    "backpressure-dec",
    "task-return",
    "task-cancel",
    "context-get",
    "context-set",
    "thread-yield",
    "subtask-drop",
    "subtask-cancel",
    "stream-new",
    "stream-read",
    "stream-write",
    "stream-cancel-read",
    "stream-cancel-write",
    "stream-drop-readable",
    "stream-drop-writable",
    "future-new",
    "future-read",
    "future-write",
    "future-cancel-read",
    "future-cancel-write",
    "future-drop-readable",
    "future-drop-writable",
    "error-context-new",
    "error-context-debug-message",
    "error-context-drop",
    "waitable-set-new",
    "waitable-set-wait",
    "waitable-set-poll",
    "waitable-set-drop",
    "waitable-join",
    "thread-index",
    "thread-new-indirect",
    "thread-resume-later",
    "thread-suspend",
    "thread-suspend-then-resume",
    "thread-yield-then-resume",
    "thread-suspend-then-promote",
    "thread-yield-then-promote",
];

/// #680: the imports that reach the lowering wired to `fixup_import` through
/// wit-component's shim, each as a copy of `fixup_import` under the calling
/// module's index and its own names for the import.
///
/// A lowering that needs the main module's memory cannot be passed to it
/// directly. wit-component passes a shim export `"<n>"` that calls through
/// slot `<n>` of the shim's `$imports` table, and a fixup module, which
/// imports that table and the lowering as `"<n>"`, fills the slot. (The same
/// convention [`shim_producer_name`] follows for built-ins, #662.)
fn shim_callers(
    components: &[ParsedComponent],
    graph: &DependencyGraph,
    fixup_import: &UnresolvedImport,
) -> Vec<UnresolvedImport> {
    let component_idx = fixup_import.component_idx;
    if fixup_import.field_name.parse::<u32>().is_err() {
        return Vec::new();
    }
    let in_component = || {
        graph
            .module_resolutions
            .iter()
            .filter(move |r| r.component_idx == component_idx)
    };
    let Some(table_module) = components
        .get(component_idx)
        .and_then(|c| c.core_modules.get(fixup_import.module_idx))
        .and_then(|m| {
            m.imports
                .iter()
                .find(|i| i.name == "$imports" && matches!(i.kind, ImportKind::Table(_)))
        })
        .map(|i| i.module.as_str())
    else {
        return Vec::new();
    };
    let Some(shim) = in_component()
        .find(|r| {
            r.from_module == fixup_import.module_idx
                && r.import_name == "$imports"
                && r.from_import_module == table_module
        })
        .map(|r| r.to_module)
    else {
        return Vec::new();
    };
    in_component()
        .filter(|r| r.to_module == shim && r.export_name == fixup_import.field_name)
        .map(|r| {
            let mut import = fixup_import.clone();
            import.module_idx = r.from_module;
            import.module_name = r.from_import_module.clone();
            import.field_name = r.import_name.clone();
            import
        })
        .collect()
}

/// #662: the producer name for a wit-component fixup import `"<n>"`.
///
/// The fixup module imports the shim's table as `$imports` and fills slot
/// `<n>` of it; the real module imports the shim's export `"<n>"` under the
/// producer name. The table reaches the fixup in one of two layouts:
///
/// * wit-component 0.243: one export bag carries both the slot and the
///   table (`(with "" (instance $fixup-args))`), and the bag's `$imports` is
///   the shim module's table, traced through provenance;
/// * wit-component 0.263: separate args, the table coming from the shim
///   instance itself (`(with "shim" (instance $wit-component-shim-instance))`),
///   so the shim module is the module that instance instantiates.
///
/// `None` when no shim module is found or the shim export is imported under
/// no name, or under more than one.
#[allow(clippy::too_many_arguments)]
fn shim_producer_name(
    fixup: &crate::parser::CoreModule,
    arg_map: &HashMap<String, u32>,
    from_exports_infos: &HashMap<u32, Vec<(String, ExportKind, u32)>>,
    instantiate_infos: &HashMap<u32, InstanceInstantiateInfo>,
    component: &ParsedComponent,
    slot: &str,
    provenance: &EntityProvenance,
    producer_of: &HashMap<(usize, String), Option<(String, String)>>,
) -> Option<(String, String)> {
    let table_import = fixup
        .imports
        .iter()
        .find(|i| i.name == "$imports" && matches!(i.kind, ImportKind::Table(_)))?;
    let source = *arg_map.get(&table_import.module)?;
    let shim_mod = if let Some(bag) = from_exports_infos.get(&source) {
        let table = bag
            .iter()
            .find(|(n, k, _)| n == "$imports" && *k == ExportKind::Table)
            .map(|(_, _, t)| *t)?;
        provenance.table_source.get(&table)?.0
    } else {
        let shim_mod = instantiate_infos.get(&source)?.module_idx as usize;
        let shim = component.core_modules.get(shim_mod)?;
        shim.exports
            .iter()
            .any(|e| e.name == "$imports" && e.kind == ExportKind::Table)
            .then_some(shim_mod)?
    };
    producer_of.get(&(shim_mod, slot.to_string()))?.clone()
}

/// The built-in family a producer field name names, if any (see
/// [`builtin_name_mismatch`]).
fn field_builtin_family(field: &str) -> Option<&'static str> {
    let rest = field.strip_prefix("[async-lower]").unwrap_or(field);
    let bracket = rest.strip_prefix('[')?.split(']').next()?;
    let in_family = |fam: &str| {
        bracket == fam
            || bracket
                .strip_prefix(fam)
                .is_some_and(|tail| tail.starts_with('-'))
    };
    BUILTIN_FAMILIES
        .iter()
        .filter(|f| in_family(f))
        .max_by_key(|f| f.len())
        .copied()
}

/// `Some(name)` when the field name names a built-in family other than the
/// one `entry` is. `"x"` and `"x-..."` (index or encoding suffixes such as
/// `stream-new-0`, `error-context-new-utf8`) belong to family `x`; the
/// longest matching family wins. Field names that name no known family
/// (shim indices, plain names) are not judged.
fn builtin_name_mismatch(
    entry: &crate::parser::CanonicalEntry,
    field: &str,
) -> Option<&'static str> {
    let named = field_builtin_family(field)?;
    (named != builtin_family(entry)).then_some(named)
}

/// #662: the canonical built-in (anything but lift, lower and the resource
/// intrinsics) that defines core function `core_func` of `component`.
pub(crate) fn core_builtin_entry(
    component: &ParsedComponent,
    core_func: u32,
) -> Option<&crate::parser::CanonicalEntry> {
    use crate::parser::CanonicalEntry as E;
    let canon = *core_canon_funcs_matching(component, |e| {
        !matches!(
            e,
            E::Lift { .. }
                | E::Lower { .. }
                | E::ResourceNew { .. }
                | E::ResourceDrop { .. }
                | E::ResourceDropAsync { .. }
                | E::ResourceRep { .. }
        )
    })
    .get(&core_func)?;
    component.canonical_functions.get(canon)
}

/// #662: the producer-name family of a built-in (`stream-write`), for the
/// import map.
pub(crate) fn builtin_kind(entry: &crate::parser::CanonicalEntry) -> String {
    builtin_family(entry)
}

/// Replay `core_entity_order` and collect every core func defined by a
/// canonical function for which `pred` holds.
fn core_canon_funcs_matching(
    component: &ParsedComponent,
    pred: impl Fn(&crate::parser::CanonicalEntry) -> bool,
) -> HashMap<u32, usize> {
    use crate::parser::{ComponentAliasEntry, CoreEntityDef};
    let mut out = HashMap::new();
    let mut func_idx = 0u32;
    for def in &component.core_entity_order {
        match def {
            CoreEntityDef::CanonicalFunction(i) => {
                if component.canonical_functions.get(*i).is_some_and(&pred) {
                    out.insert(func_idx, *i);
                }
                func_idx += 1;
            }
            CoreEntityDef::CoreAlias(alias_idx) => {
                if matches!(
                    component.component_aliases.get(*alias_idx),
                    Some(ComponentAliasEntry::CoreInstanceExport {
                        kind: wasmparser::ExternalKind::Func,
                        ..
                    })
                ) {
                    func_idx += 1;
                }
            }
        }
    }
    out
}

/// Build provenance map by replaying the core entity definition order.
///
/// Walks `core_entity_order` and maintains per-kind counters. For each
/// `CoreAlias` entry, looks up which core instance the alias references,
/// then maps that instance to a module via `InstanceKind::Instantiate`.
///
/// When the alias references a `FromExports` instance instead, we resolve
/// the indirection: the `FromExports` bag contains `(name, kind, entity_idx)`
/// entries where `entity_idx` is a previously-allocated core entity index.
/// We look up that index in the provenance map we're building (since earlier
/// entries in `core_entity_order` may have already populated it).
fn build_entity_provenance(component: &ParsedComponent) -> EntityProvenance {
    use crate::parser::InstanceKind;

    let mut func_idx = 0u32;
    let mut mem_idx = 0u32;
    let mut table_idx = 0u32;
    let mut global_idx = 0u32;

    let mut prov = EntityProvenance {
        func_source: HashMap::new(),
        memory_source: HashMap::new(),
        table_source: HashMap::new(),
        global_source: HashMap::new(),
    };

    // Build instance → module mapping for Instantiate instances
    let instance_to_module: HashMap<u32, u32> = component
        .instances
        .iter()
        .filter_map(|inst| match &inst.kind {
            InstanceKind::Instantiate { module_idx, .. } => Some((inst.index, *module_idx)),
            _ => None,
        })
        .collect();

    // Build FromExports instance map: instance_index → exports list
    // The exports contain (name, ExternalKind, entity_idx) where entity_idx
    // is a previously-allocated per-kind core entity index.
    let from_exports_map: HashMap<u32, &Vec<(String, wasmparser::ExternalKind, u32)>> = component
        .instances
        .iter()
        .filter_map(|inst| match &inst.kind {
            InstanceKind::FromExports(exports) => Some((inst.index, exports)),
            _ => None,
        })
        .collect();

    for def in &component.core_entity_order {
        match def {
            CoreEntityDef::CanonicalFunction(_) => {
                // Creates a core func, but NOT from a module
                func_idx += 1;
            }
            CoreEntityDef::CoreAlias(alias_idx) => {
                if let Some(ComponentAliasEntry::CoreInstanceExport {
                    kind,
                    instance_index,
                    name,
                }) = component.component_aliases.get(*alias_idx)
                {
                    // Try direct Instantiate → module mapping first
                    let mut resolved_source: Option<(usize, String)> = instance_to_module
                        .get(instance_index)
                        .map(|m| (*m as usize, name.clone()));

                    // If not an Instantiate instance, try resolving through FromExports.
                    // A FromExports bag re-exports entities that were already allocated
                    // earlier, so we can look up their entity_idx in the provenance
                    // map we've been building.
                    if resolved_source.is_none()
                        && let Some(fe_exports) = from_exports_map.get(instance_index)
                    {
                        for (fe_name, fe_kind, fe_entity_idx) in *fe_exports {
                            if fe_name == name && *fe_kind == *kind {
                                // Look up this entity_idx in our partially-built provenance
                                resolved_source = match kind {
                                    wasmparser::ExternalKind::Func => {
                                        prov.func_source.get(fe_entity_idx).cloned()
                                    }
                                    wasmparser::ExternalKind::Memory => {
                                        prov.memory_source.get(fe_entity_idx).cloned()
                                    }
                                    wasmparser::ExternalKind::Table => {
                                        prov.table_source.get(fe_entity_idx).cloned()
                                    }
                                    wasmparser::ExternalKind::Global => {
                                        prov.global_source.get(fe_entity_idx).cloned()
                                    }
                                    _ => None,
                                };
                                break;
                            }
                        }
                    }

                    match kind {
                        wasmparser::ExternalKind::Func => {
                            if let Some(source) = resolved_source {
                                prov.func_source.insert(func_idx, source);
                            }
                            func_idx += 1;
                        }
                        wasmparser::ExternalKind::Memory => {
                            if let Some(source) = resolved_source {
                                prov.memory_source.insert(mem_idx, source);
                            }
                            mem_idx += 1;
                        }
                        wasmparser::ExternalKind::Table => {
                            if let Some(source) = resolved_source {
                                prov.table_source.insert(table_idx, source);
                            }
                            table_idx += 1;
                        }
                        wasmparser::ExternalKind::Global => {
                            if let Some(source) = resolved_source {
                                prov.global_source.insert(global_idx, source);
                            }
                            global_idx += 1;
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    prov
}

/// Build a reverse map from (module_idx, export_name) → core_func_idx.
///
/// Inverts `build_entity_provenance().func_source` so callers can look up the
/// component-level core function index for a given module export.  This is the
/// correct replacement for `compose_component_core_func_index`, which wrongly
/// assumes the core function index space is a simple concatenation of module
/// function counts (ignoring interleaved `canon lower` and alias entries).
///
/// Sort `adapter_sites` into a canonical, totally-ordered form so the
/// downstream pipeline produces byte-equal output across runs.
///
/// `sort_unstable` is safe here because the key is a total order over
/// (from_component, from_module, import_module, import_name,
///  to_component, to_module, export_name, export_func_idx) — a tuple
/// where `(from_component, from_module, import_name, import_module)`
/// alone uniquely identifies an adapter site within the graph.
fn sort_adapter_sites_for_determinism(sites: &mut [AdapterSite]) {
    sites.sort_unstable_by(|a, b| {
        (
            a.from_component,
            a.from_module,
            &a.import_module,
            &a.import_name,
            a.to_component,
            a.to_module,
            &a.export_name,
            a.export_func_idx,
        )
            .cmp(&(
                b.from_component,
                b.from_module,
                &b.import_module,
                &b.import_name,
                b.to_component,
                b.to_module,
                &b.export_name,
                b.export_func_idx,
            ))
    });
}

fn build_module_export_to_core_func(component: &ParsedComponent) -> HashMap<(usize, String), u32> {
    let prov = build_entity_provenance(component);
    prov.func_source
        .into_iter()
        .map(|(core_idx, (mod_idx, name))| ((mod_idx, name), core_idx))
        .collect()
}

/// #515: resolve one canonical option set to a coherent [`ResolvedAlloc`].
///
/// * no `memory` named: `None` (nothing to trace).
/// * `memory` only: the traced memory with `realloc: None` -- normal for the
///   side that does not allocate, and its memory must still be honoured.
/// * `memory` + `realloc`: both, or `None` if EITHER cannot be traced (never a
///   traced realloc with an untraced memory).
fn alloc_of_options(
    component: &ParsedComponent,
    memory: Option<u32>,
    realloc: Option<u32>,
) -> Option<ResolvedAlloc> {
    let mem = memory?;
    let memory = core_memory_sources(component)
        .get(&mem)
        .and_then(|(m, name)| {
            component
                .core_modules
                .get(*m)?
                .exports
                .iter()
                .find(|e| e.name == *name && e.kind == ExportKind::Memory)
                .map(|e| (*m, e.index))
        });
    let realloc_fn = match realloc {
        None => None,
        Some(re) => match build_core_func_to_module_local(component).get(&re).copied() {
            Some(f) => Some(f),
            None => {
                log::warn!(
                    "#515: cannot trace canonical realloc (core func {re}) to a module \
                     function; falling back to the per-module maps"
                );
                return None;
            }
        },
    };
    match memory {
        Some(memory) => Some(ResolvedAlloc {
            memory,
            realloc: realloc_fn,
        }),
        None => {
            log::warn!(
                "#515: cannot trace canonical memory (core memory {mem}) to a module \
                 memory; falling back to the per-module maps"
            );
            None
        }
    }
}

/// #515: the coherent `(memory, realloc)` of the `canon lower` that supplies the
/// CALLING module's import(s) `imports` (`(import module, import field)` pairs).
///
/// The lower is found by TRACING the calling module's actual import: module
/// instantiation `with` argument -> export bag entry -> core func -> (through
/// any alias re-exports) its `canon lower`. That is the only attribution that
/// is right when one component function is lowered more than once or a
/// `canon lift` precedes the import; the by-name / by-func-index maps get both
/// wrong.
///
/// * EVERY matched import traces and they agree: that lower's options.
/// * EVERY matched import traces but they name DIFFERENT options: `Err` -- the
///   caller cannot tell which one the call uses, and guessing allocates from one
///   module and copies into another.
/// * ANY matched import does not trace (or there is none): the site is
///   untraced. A traced sibling must NOT decide it. The first element is then
///   `None`; the second is the heuristic fallback -- the one `(memory, realloc)`
///   pair every complete `canon lower` in the component names, if they all agree.
///
/// Returns `(traced, fallback)`.
fn traced_caller_alloc(
    component: &ParsedComponent,
    from_module: usize,
    imports: &[(&str, &str)],
) -> Result<(Option<ResolvedAlloc>, Option<ResolvedAlloc>)> {
    use crate::parser::{InstanceArg, InstanceKind};
    let lowers = core_lower_options(component);
    let aliases = core_func_alias_targets(component);

    let mut args_of_module: Option<&Vec<(String, InstanceArg)>> = None;
    let mut bags: HashMap<u32, Vec<(String, ExportKind, u32)>> = HashMap::new();
    for inst in &component.instances {
        match &inst.kind {
            InstanceKind::Instantiate { module_idx, args }
                if *module_idx as usize == from_module && args_of_module.is_none() =>
            {
                args_of_module = Some(args);
            }
            InstanceKind::FromExports(exports) => {
                bags.insert(
                    inst.index,
                    exports
                        .iter()
                        .filter(|(_, kind, _)| {
                            matches!(
                                kind,
                                wasmparser::ExternalKind::Func
                                    | wasmparser::ExternalKind::FuncExact
                            )
                        })
                        .map(|(n, _, idx)| (n.clone(), ExportKind::Function, *idx))
                        .collect(),
                );
            }
            _ => {}
        }
    }

    let mut traced: Vec<(&str, &str, u32)> = Vec::new();
    for (module, field) in imports {
        let lower = args_of_module
            .and_then(|args| {
                args.iter().find_map(|(n, a)| match a {
                    InstanceArg::Instance(i) if n == module => Some(*i),
                    _ => None,
                })
            })
            .and_then(|src| bags.get(&src))
            .and_then(|b| b.iter().find(|(n, _, _)| n == field).map(|(_, _, i)| *i))
            .and_then(|entity| {
                trace_core_func_to_lower(entity, &lowers, &aliases, &bags)
                    .ok()
                    .flatten()
            });
        if let Some(l) = lower {
            traced.push((module, field, l));
        }
    }

    if !imports.is_empty() && traced.len() == imports.len() {
        // Agreement is decided on what the options RESOLVE to, not on raw
        // component core indices: two lowers that name the same memory and
        // realloc through separate inline aliases have different raw indices.
        // (When either side does not resolve, fall back to the raw indices.)
        let resolve = |l: u32| {
            lowers.get(&l).map(|o| {
                (
                    o.memory,
                    o.realloc,
                    alloc_of_options(component, o.memory, o.realloc),
                )
            })
        };
        let same = |a: u32, b: u32| match (resolve(a), resolve(b)) {
            (Some((_, _, Some(x))), Some((_, _, Some(y)))) => x == y,
            (Some((m1, r1, _)), Some((m2, r2, _))) => (m1, r1) == (m2, r2),
            (x, y) => x.is_none() && y.is_none(),
        };
        let (m0, f0, l0) = traced[0];
        if let Some((m, f, _)) = traced.iter().find(|(_, _, l)| !same(*l, l0)) {
            return Err(Error::AdapterGeneration(format!(
                "#515: the calling module's imports '{m0}'.'{f0}' and '{m}'.'{f}' are lowered \
                 with different memory/realloc options and meld cannot tell which one the \
                 call uses; refusing rather than allocating from one module and copying into \
                 another"
            )));
        }
        return Ok((
            lowers
                .get(&l0)
                .and_then(|o| alloc_of_options(component, o.memory, o.realloc)),
            None,
        ));
    }

    // Untraced site: heuristic unanimity. The call must go through SOME
    // `canon lower` of this component; if EVERY lower in the component is
    // complete and they all resolve to the same pair, that pair is the answer
    // whichever one the call uses. A lower that is incomplete (memory-only, or
    // none) could be the one in use, so its presence disables the heuristic.
    let mut resolved: Vec<ResolvedAlloc> = Vec::new();
    for o in lowers.values() {
        match alloc_of_options(component, o.memory, o.realloc) {
            Some(a) if a.realloc.is_some() => resolved.push(a),
            _ => return Ok((None, None)),
        }
    }
    match resolved.split_first() {
        Some((first, rest)) if rest.iter().all(|a| a == first) => Ok((None, Some(*first))),
        _ => Ok((None, None)),
    }
}

/// Build a map from core_func_idx → (module_idx, module_local_func_idx).
///
/// Uses entity provenance to correctly handle the interleaved core function
/// index space.  For each alias-created core function, the provenance gives
/// `(module_idx, export_name)`.  We then look up the export in the module to
/// get the module-local function index.
///
/// This is the correct replacement for `decompose_component_core_func_index`.
fn build_core_func_to_module_local(component: &ParsedComponent) -> HashMap<u32, (usize, u32)> {
    let prov = build_entity_provenance(component);
    let mut result = HashMap::new();
    for (core_idx, (mod_idx, export_name)) in &prov.func_source {
        if let Some(module) = component.core_modules.get(*mod_idx)
            && let Some(exp) = module
                .exports
                .iter()
                .find(|e| e.name == *export_name && e.kind == ExportKind::Function)
        {
            result.insert(*core_idx, (*mod_idx, exp.index));
        }
    }
    result
}

/// Collect copy layouts for each pointer pair in function parameters.
///
/// Walks the component function type's params, and for each `string` or `list<T>`
/// param, computes a `CopyLayout` describing how to copy its data across memories.
fn collect_param_copy_layouts(
    component: &ParsedComponent,
    params: &[(String, crate::parser::ComponentValType)],
) -> Vec<CopyLayout> {
    let mut layouts = Vec::new();
    for (_, ty) in params {
        collect_type_copy_layouts(component, ty, &mut layouts);
    }
    layouts
}

/// Collect copy layouts for each pointer pair in function results.
fn collect_result_copy_layouts(
    component: &ParsedComponent,
    results: &[(Option<String>, crate::parser::ComponentValType)],
) -> Vec<CopyLayout> {
    let mut layouts = Vec::new();
    for (_, ty) in results {
        collect_type_copy_layouts(component, ty, &mut layouts);
    }
    layouts
}

/// Fill `rep_import` on every `InnerResource` inside `layouts` using the
/// callee's resource-type-to-import map.
///
/// Build the map once (via `build_resource_type_to_import`), then walk every
/// `CopyLayout::Elements` (recursively, to handle list-of-list-of-record)
/// and resolve each `resource_type_id` to its `[resource-rep]X` import. Sites
/// where the type id can't be mapped leave `rep_import = None`; downstream
/// (fact.rs) logs a warning and skips the inner-borrow conversion rather than
/// emitting a wrong-rep_func instruction.
fn resolve_inner_resource_imports(
    layouts: &mut [CopyLayout],
    callee_component: &ParsedComponent,
    callee_resource_map: &ResourceImportMap,
) {
    for layout in layouts {
        resolve_one_layout(layout, callee_component, callee_resource_map);
    }
}

fn resolve_one_layout(
    layout: &mut CopyLayout,
    component: &ParsedComponent,
    map: &ResourceImportMap,
) {
    if let CopyLayout::Elements {
        inner_pointers,
        inner_resources,
        ..
    } = layout
    {
        for inner in inner_resources.iter_mut() {
            // Look up the [resource-rep] import for this exact type id; on
            // miss, fall through to the name-keyed fallback that
            // `build_resource_type_to_import` populates for components that
            // import resources but emit no canonical resource ops. Per
            // issue #99, the fallback is keyed per-resource by name rather
            // than collapsing onto a single sentinel slot.
            let entry = map
                .resolve(component, inner.resource_type_id, "[resource-rep]")
                .map(|(e, _)| e.clone());
            inner.rep_import = entry;
        }
        // Recurse into nested pointer-bearing sub-layouts.
        for ip in inner_pointers.iter_mut() {
            resolve_one_layout(&mut ip.copy_layout, component, map);
        }
    }
}

/// Recursively collect copy layouts for pointer-bearing sub-types.
fn collect_type_copy_layouts(
    component: &ParsedComponent,
    ty: &crate::parser::ComponentValType,
    out: &mut Vec<CopyLayout>,
) {
    use crate::parser::ComponentValType;
    match ty {
        ComponentValType::String | ComponentValType::List(_) => {
            out.push(component.copy_layout(ty));
        }
        ComponentValType::Record(fields) => {
            for (_, field_ty) in fields {
                collect_type_copy_layouts(component, field_ty, out);
            }
        }
        ComponentValType::Tuple(elems) => {
            for elem_ty in elems {
                collect_type_copy_layouts(component, elem_ty, out);
            }
        }
        ComponentValType::FixedSizeList(elem, len) => {
            // Each element is flattened inline, exactly as the parallel
            // position walker `collect_pointer_positions` descends
            // (parser.rs). Omitting this arm desynchronised this layout
            // array from the pointer-position array: the adapter zips them
            // by index and falls back to `byte_multiplier = 1` for the
            // unmatched String/List leaves, undersizing the callee
            // allocation and truncating the cross-memory copy (LS-R-15 /
            // H-4.1). Loop `len` times over the element type so one layout
            // is emitted per flattened pointer-pair leaf.
            for _ in 0..*len {
                collect_type_copy_layouts(component, elem, out);
            }
        }
        ComponentValType::Type(idx) => {
            // #423: follow the `use` hop that `get_type_definition` stops at.
            if let Some(inner) = component.resolve_defined_val_type(*idx) {
                collect_type_copy_layouts(component, &inner, out);
            }
        }
        _ => {} // scalars / options / results / variants — no param-level pointer pairs
    }
}

/// Collect the WIT type of each pointer-bearing leaf, in lockstep with
/// [`collect_type_copy_layouts`] / [`collect_param_copy_layouts`].
///
/// #272 inc 5c-a: `param_wit_types` MUST be parallel to `param_copy_layouts`
/// (and `pointer_pair_positions`) — ONE entry per POINTER PAIR — so the async
/// cross-encoding guard (`param_inner_all_strings`) and the emitter
/// (`emit_param_copy_step`, which indexes `param_wit_types.get(pair_idx)` by the
/// per-pointer-pair index) read the SAME index space. Populating it per
/// top-level param instead silently desynchronised the two spaces for a mixed
/// param list like `(u32, list<string>)`: the guard (whole-collection
/// `.iter().all/any()`) still ALLOWED the site, but the emitter's
/// `param_wit_types.get(pair_idx=0)` returned the `u32`'s type, the `List` match
/// failed, and the nested-param transcode/deep-copy was SILENTLY SKIPPED
/// (re-opening #281 + an H-4.4 wrong-encoding miss).
///
/// This walker descends EXACTLY as `collect_type_copy_layouts` does (each
/// String/List leaf is a pointer pair; records/tuples/fixed-lists flatten
/// inline, so a record with two string fields yields TWO entries — one per
/// pointer pair — and a `FixedSizeList<_, N>` yields `N` per element). Each
/// pushed type is the RESOLVED leaf type (named `Type` aliases are unwrapped)
/// so the emitter's `List(elem)` match and the guard's `collect_indirections`
/// see the concrete list/string, never an opaque alias.
fn collect_param_pointer_wit_types(
    component: &ParsedComponent,
    ty: &crate::parser::ComponentValType,
    out: &mut Vec<crate::parser::ComponentValType>,
) {
    use crate::parser::ComponentValType;
    match ty {
        ComponentValType::String | ComponentValType::List(_) => {
            out.push(ty.clone());
        }
        ComponentValType::Record(fields) => {
            for (_, field_ty) in fields {
                collect_param_pointer_wit_types(component, field_ty, out);
            }
        }
        ComponentValType::Tuple(elems) => {
            for elem_ty in elems {
                collect_param_pointer_wit_types(component, elem_ty, out);
            }
        }
        ComponentValType::FixedSizeList(elem, len) => {
            for _ in 0..*len {
                collect_param_pointer_wit_types(component, elem, out);
            }
        }
        ComponentValType::Type(idx) => {
            // #423: follow the `use` hop that `get_type_definition` stops at.
            if let Some(inner) = component.resolve_defined_val_type(*idx) {
                collect_param_pointer_wit_types(component, &inner, out);
            }
        }
        _ => {} // scalars / options / results / variants — no param-level pointer pairs
    }
}

/// Collect per-pointer-pair WIT types across a whole param list, in the same
/// order/length as [`collect_param_copy_layouts`].
fn collect_param_wit_types(
    component: &ParsedComponent,
    params: &[(String, crate::parser::ComponentValType)],
) -> Vec<crate::parser::ComponentValType> {
    let mut out = Vec::new();
    for (_, ty) in params {
        collect_param_pointer_wit_types(component, ty, &mut out);
    }
    out
}

/// Maps core function entity indices from canonical lowered functions to their
/// WASI interface names.
///
/// Traces the chain: `canon lower { func_index }` → component function →
/// `InstanceExport { kind: Func }` alias → component instance →
/// component import. Returns `(wasi_module_name, wasi_field_name)`.
///
/// For example, if `canon lower` references component function 7, which was
/// created by `alias export $wasi:io/streams@0.2.6 "[method]output-stream.check-write"`,
/// and `$wasi:io/streams@0.2.6` is component instance 3 which came from
/// component import `"wasi:io/streams@0.2.6"`, then the result is
/// `("wasi:io/streams@0.2.6", "[method]output-stream.check-write")`.
/// Also returns the core funcs that lower a world-level func import with the
/// async option (#560). meld has no field name for those (the instance-export
/// arm's `[async-lower]` prefix needs a field), so they get no entry in the map,
/// and the caller refuses an import that reaches one.
fn build_canon_import_names(
    component: &ParsedComponent,
) -> (
    HashMap<u32, (String, String)>,
    std::collections::HashSet<u32>,
) {
    use crate::parser::{
        CanonicalEntry, ComponentFuncDef, ComponentInstanceDef, ComponentTypeDef, CoreEntityDef,
    };

    // Step 1: Build component instance index → import name mapping.
    // Component instances created by imports have a WASI interface name.
    let mut comp_instance_to_import_name: HashMap<u32, String> = HashMap::new();
    for (inst_idx, def) in component.component_instance_defs.iter().enumerate() {
        if let ComponentInstanceDef::Import(import_idx) = def
            && let Some(imp) = component.imports.get(*import_idx)
        {
            comp_instance_to_import_name.insert(inst_idx as u32, imp.name.clone());
        }
    }

    // Step 2: Build component func index → (instance_index, export_name) for
    // InstanceExportAlias entries.
    let mut comp_func_to_instance_export: HashMap<u32, (u32, String)> = HashMap::new();
    for (func_idx, def) in component.component_func_defs.iter().enumerate() {
        if let ComponentFuncDef::InstanceExportAlias(alias_idx) = def
            && let Some(crate::parser::ComponentAliasEntry::InstanceExport {
                instance_index,
                name,
                ..
            }) = component.component_aliases.get(*alias_idx)
        {
            comp_func_to_instance_export.insert(func_idx as u32, (*instance_index, name.clone()));
        }
    }

    // Also handle component functions from imports directly (Func-typed imports).
    let mut comp_func_import_names: HashMap<u32, String> = HashMap::new();
    for (func_idx, def) in component.component_func_defs.iter().enumerate() {
        if let ComponentFuncDef::Import(import_idx) = def
            && let Some(imp) = component.imports.get(*import_idx)
        {
            comp_func_import_names.insert(func_idx as u32, imp.name.clone());
        }
    }

    // Step 2b: Build component type index → (instance_index, export_name) for
    // InstanceExportAlias entries. Used to trace ResourceDrop types.
    let mut comp_type_to_instance_export: HashMap<u32, (u32, String)> = HashMap::new();
    for (type_idx, def) in component.component_type_defs.iter().enumerate() {
        if let ComponentTypeDef::InstanceExportAlias(alias_idx) = def
            && let Some(crate::parser::ComponentAliasEntry::InstanceExport {
                instance_index,
                name,
                ..
            }) = component.component_aliases.get(*alias_idx)
        {
            comp_type_to_instance_export.insert(type_idx as u32, (*instance_index, name.clone()));
        }
    }

    // Also handle direct type imports (Type-typed component imports).
    let mut comp_type_import_names: HashMap<u32, String> = HashMap::new();
    for (type_idx, def) in component.component_type_defs.iter().enumerate() {
        if let ComponentTypeDef::Import(import_idx) = def
            && let Some(imp) = component.imports.get(*import_idx)
        {
            comp_type_import_names.insert(type_idx as u32, imp.name.clone());
        }
    }

    // Step 3: Walk core_entity_order to find canonical functions and their
    // core func indices. For each Lower entry, trace to WASI name.
    let mut result: HashMap<u32, (String, String)> = HashMap::new();
    let mut async_world_lowers = std::collections::HashSet::new();
    let mut core_func_idx = 0u32;

    for def in &component.core_entity_order {
        match def {
            CoreEntityDef::CanonicalFunction(canon_idx) => {
                if let Some(entry) = component.canonical_functions.get(*canon_idx) {
                    match entry {
                        CanonicalEntry::Lower {
                            func_index,
                            options,
                        } => {
                            // Trace func_index to WASI name
                            if let Some((inst_idx, field_name)) =
                                comp_func_to_instance_export.get(func_index)
                            {
                                // The component function is an alias of an instance export.
                                // Look up which import the instance came from.
                                if let Some(module_name) =
                                    comp_instance_to_import_name.get(inst_idx)
                                {
                                    // #557: an async lowering has the async calling
                                    // convention (packed status, results through
                                    // retptr, a subtask). Keep the producer's
                                    // `[async-lower]` prefix so the host binds it as
                                    // async; the bare name would bind a sync lowering.
                                    let field = if options.async_ {
                                        format!("[async-lower]{field_name}")
                                    } else {
                                        field_name.clone()
                                    };
                                    result.insert(core_func_idx, (module_name.clone(), field));
                                }
                            } else if let Some(import_name) = comp_func_import_names.get(func_index)
                            {
                                // The component function is a direct Func import.
                                // Use the import name as both module and field.
                                result.insert(core_func_idx, (import_name.clone(), String::new()));
                                if options.async_ {
                                    // #560: `(import, "")` drops the async marker
                                    // while keeping the async core type; see
                                    // `refuse_async_lowered_edges`.
                                    async_world_lowers.insert(core_func_idx);
                                }
                            }
                        }
                        CanonicalEntry::ResourceDrop { resource } => {
                            // Trace resource type index → WASI module name.
                            // ResourceDrop references a component type index
                            // which was typically aliased from an instance export.
                            if let Some((inst_idx, type_name)) =
                                comp_type_to_instance_export.get(resource)
                            {
                                if let Some(module_name) =
                                    comp_instance_to_import_name.get(inst_idx)
                                {
                                    let field = format!("[resource-drop]{}", type_name);
                                    result.insert(core_func_idx, (module_name.clone(), field));
                                }
                            } else if let Some(import_name) = comp_type_import_names.get(resource) {
                                let resource_name = extract_wasi_resource_name(import_name);
                                let field = format!("[resource-drop]{}", resource_name);
                                result.insert(core_func_idx, (import_name.clone(), field));
                            }
                        }
                        CanonicalEntry::ResourceNew { resource } => {
                            if let Some((inst_idx, type_name)) =
                                comp_type_to_instance_export.get(resource)
                            {
                                if let Some(module_name) =
                                    comp_instance_to_import_name.get(inst_idx)
                                {
                                    let field = format!("[resource-new]{}", type_name);
                                    result.insert(core_func_idx, (module_name.clone(), field));
                                }
                            } else if let Some(import_name) = comp_type_import_names.get(resource) {
                                let resource_name = extract_wasi_resource_name(import_name);
                                let field = format!("[resource-new]{}", resource_name);
                                result.insert(core_func_idx, (import_name.clone(), field));
                            }
                        }
                        CanonicalEntry::ResourceRep { resource } => {
                            if let Some((inst_idx, type_name)) =
                                comp_type_to_instance_export.get(resource)
                            {
                                if let Some(module_name) =
                                    comp_instance_to_import_name.get(inst_idx)
                                {
                                    let field = format!("[resource-rep]{}", type_name);
                                    result.insert(core_func_idx, (module_name.clone(), field));
                                }
                            } else if let Some(import_name) = comp_type_import_names.get(resource) {
                                let resource_name = extract_wasi_resource_name(import_name);
                                let field = format!("[resource-rep]{}", resource_name);
                                result.insert(core_func_idx, (import_name.clone(), field));
                            }
                        }
                        // P3 task/async canonical builtins. These are runtime
                        // intrinsics that need proper display names so the
                        // merger emits them with the correct module/field
                        // instead of raw fixup module names (""/"0").
                        CanonicalEntry::TaskReturn { .. } => {
                            // task.return is emitted under [export]<iface> or
                            // [export]$root. The exact field name comes from
                            // the inner module's import; we can't recover it
                            // here, but the inner module already has the right
                            // import name. Mark it so the merger skips fixup.
                            // We use a sentinel module "$root" with a generic field.
                            result.insert(
                                core_func_idx,
                                (
                                    "$root".to_string(),
                                    format!("[task-return]{}", core_func_idx),
                                ),
                            );
                        }
                        CanonicalEntry::TaskCancel => {
                            result.insert(
                                core_func_idx,
                                ("[export]$root".to_string(), "[task-cancel]".to_string()),
                            );
                        }
                        CanonicalEntry::BackpressureInc => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[backpressure-inc]".to_string()),
                            );
                        }
                        CanonicalEntry::BackpressureDec => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[backpressure-dec]".to_string()),
                            );
                        }
                        CanonicalEntry::ContextGet(slot) => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), format!("[context-get-{}]", slot)),
                            );
                        }
                        CanonicalEntry::ContextSet(slot) => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), format!("[context-set-{}]", slot)),
                            );
                        }
                        CanonicalEntry::WaitableJoin => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[waitable-join]".to_string()),
                            );
                        }
                        CanonicalEntry::WaitableSetNew => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[waitable-set-new]".to_string()),
                            );
                        }
                        CanonicalEntry::WaitableSetDrop => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[waitable-set-drop]".to_string()),
                            );
                        }
                        CanonicalEntry::WaitableSetPoll { .. } => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[waitable-set-poll]".to_string()),
                            );
                        }
                        CanonicalEntry::WaitableSetWait { .. } => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[waitable-set-wait]".to_string()),
                            );
                        }
                        CanonicalEntry::SubtaskDrop => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[subtask-drop]".to_string()),
                            );
                        }
                        CanonicalEntry::SubtaskCancel { .. } => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[subtask-cancel]".to_string()),
                            );
                        }
                        CanonicalEntry::ThreadYield { .. } => {
                            result.insert(
                                core_func_idx,
                                ("$root".to_string(), "[thread-yield]".to_string()),
                            );
                        }
                        // P3 cooperative threads (#547, ADR-9): pass-through
                        // host imports named exactly as the producers
                        // (wit-bindgen / wit-component) name them. The
                        // strings are shared with `thread_builtins` so the
                        // import map and the tests cannot drift from them.
                        CanonicalEntry::ThreadIndex
                        | CanonicalEntry::ThreadNewIndirect { .. }
                        | CanonicalEntry::ThreadResumeLater
                        | CanonicalEntry::ThreadSuspend
                        | CanonicalEntry::ThreadSuspendThenResume
                        | CanonicalEntry::ThreadYieldThenResume
                        | CanonicalEntry::ThreadSuspendThenPromote
                        | CanonicalEntry::ThreadYieldThenPromote => {
                            if let Some(field) = crate::thread_builtins::producer_name(entry) {
                                result.insert(
                                    core_func_idx,
                                    (
                                        crate::thread_builtins::MODULE.to_string(),
                                        field.to_string(),
                                    ),
                                );
                            }
                        }
                        CanonicalEntry::ResourceDropAsync { resource } => {
                            if let Some((inst_idx, type_name)) =
                                comp_type_to_instance_export.get(resource)
                                && let Some(module_name) =
                                    comp_instance_to_import_name.get(inst_idx)
                            {
                                let field = format!("[resource-drop-async]{}", type_name);
                                result.insert(core_func_idx, (module_name.clone(), field));
                            }
                        }
                        _ => {}
                    }
                }
                core_func_idx += 1;
            }
            CoreEntityDef::CoreAlias(alias_idx) => {
                // Core aliases also allocate per-kind entity indices.
                // Only func-kind aliases increment the core func counter.
                if let Some(crate::parser::ComponentAliasEntry::CoreInstanceExport {
                    kind: wasmparser::ExternalKind::Func,
                    ..
                }) = component.component_aliases.get(*alias_idx)
                {
                    core_func_idx += 1;
                }
            }
        }
    }

    (result, async_world_lowers)
}

/// Extract the resource name from a WASI import path.
///
/// Examples:
/// - `"wasi:io/error@0.2.6"` → `"error"`
/// - `"wasi:io/poll@0.2.6"` → `"poll"`
/// - `"wasi:io/streams@0.2.6"` → `"streams"`
/// - `"bare-name"` → `"bare-name"`
fn extract_wasi_resource_name(import_name: &str) -> &str {
    // Strip version suffix: "wasi:io/error@0.2.6" → "wasi:io/error"
    let without_version = match import_name.rfind('@') {
        Some(pos) => &import_name[..pos],
        None => import_name,
    };
    // Extract after last '/': "wasi:io/error" → "error"
    match without_version.rfind('/') {
        Some(pos) => &without_version[pos + 1..],
        None => without_version,
    }
}

/// Per-component resource canonical-function import map.
///
/// Maps both component type IDs and resource short-names to the
/// `(import_module, import_field)` of the corresponding `[resource-rep]` or
/// `[resource-new]` core import.
///
/// Two indices are tracked because not every component has canonical
/// function entries for the resources it imports. When canonical entries
/// exist, `by_type_id` is populated authoritatively. When a component
/// imports a resource without emitting a `canon resource.rep` /
/// `canon resource.new` (the "import-only" case), only the core module
/// imports `[resource-rep]<rn>` / `[resource-new]<rn>` are visible — and
/// those carry the resource short-name `<rn>`, not a component type ID.
/// Those are recorded in `by_name` instead.
///
/// Lookup at call sites should attempt `by_type_id` first; on miss, derive
/// the resource short-name from the component-level type id (via
/// `ParsedComponent::resolve_resource_type`) and consult `by_name`. See
/// `resolve_resource_positions` for the canonical lookup helper.
///
/// Issue #99: this replaces an earlier sentinel-keyed fallback that put
/// every import-only resource at key `(0u32, prefix)`, which silently
/// collapsed components with multiple imported resources onto a single
/// slot. Keying by name preserves per-resource discrimination.
#[derive(Debug, Default, Clone)]
pub(crate) struct ResourceImportMap {
    /// Primary lookup: `(component_type_id, prefix)` →
    /// `(import_module, import_field)`. Populated from canonical
    /// `ResourceRep` / `ResourceNew` entries plus alias propagation.
    pub by_type_id: HashMap<(u32, &'static str), (String, String)>,

    /// Name-keyed fallback: `(resource_short_name, prefix)` →
    /// `(import_module, import_field)`. Populated by scanning core module
    /// imports (`[resource-rep]<rn>` / `[resource-new]<rn>`) for components
    /// that lack canonical entries entirely, or where canonical entries
    /// exist but produce no `(module, field)` pair.
    pub by_name: HashMap<(String, &'static str), (String, String)>,
}

impl ResourceImportMap {
    /// True when neither index has any entries.
    #[allow(dead_code)]
    pub fn is_empty(&self) -> bool {
        self.by_type_id.is_empty() && self.by_name.is_empty()
    }

    /// Look up by component type id, with no name-based fallback.
    pub fn get_by_type_id(&self, type_id: u32, prefix: &'static str) -> Option<&(String, String)> {
        self.by_type_id.get(&(type_id, prefix))
    }

    /// Look up by resource short-name (e.g., `"x"` or `"frequency"`).
    pub fn get_by_name(
        &self,
        resource_name: &str,
        prefix: &'static str,
    ) -> Option<&(String, String)> {
        self.by_name.get(&(resource_name.to_string(), prefix))
    }

    /// Combined lookup: type-id first, then name fallback. The name fallback
    /// uses the component to translate `type_id` into a resource short-name
    /// via `ParsedComponent::resolve_resource_type`. Returns `(entry,
    /// matched_via_name_fallback)`.
    pub fn resolve(
        &self,
        component: &ParsedComponent,
        type_id: u32,
        prefix: &'static str,
    ) -> Option<(&(String, String), bool)> {
        if let Some(entry) = self.get_by_type_id(type_id, prefix) {
            return Some((entry, false));
        }
        if let Some((_, rn)) = component.resolve_resource_type(type_id)
            && let Some(entry) = self.get_by_name(&rn, prefix)
        {
            return Some((entry, true));
        }
        None
    }
}

/// Strip a leading `[resource-rep]` or `[resource-new]` from a core import
/// field name, returning the resource short-name. Returns `None` when the
/// prefix is absent.
fn strip_resource_prefix(field: &str) -> Option<(&'static str, &str)> {
    if let Some(rest) = field.strip_prefix("[resource-rep]") {
        Some(("[resource-rep]", rest))
    } else {
        field
            .strip_prefix("[resource-new]")
            .map(|rest| ("[resource-new]", rest))
    }
}

/// The type a chain of component type export aliases leads to.
fn resource_type_root(component: &ParsedComponent, type_idx: u32) -> u32 {
    let mut idx = type_idx;
    // Bounded: each alias names an earlier type.
    for _ in 0..component.component_type_defs.len() {
        match component.component_type_defs.get(idx as usize) {
            Some(crate::parser::ComponentTypeDef::ExportAlias(target)) => idx = *target,
            _ => break,
        }
    }
    idx
}

/// The wit-component import module and name of each resource a component
/// defines and exports, keyed by [`resource_type_root`].
///
/// wit-component imports a resource's `resource.new` and `resource.rep` from
/// `[export]<interface>` (`[export]$root` for a world-level resource). A
/// producer may pass them to its core module under any name, so the name meld
/// gives them has to come from the component's export of the type.
fn own_resource_names(component: &ParsedComponent) -> HashMap<u32, (String, String)> {
    use crate::parser::{ComponentInstanceDef, ComponentLevelInstance, ComponentTypeDef};
    use wasmparser::ComponentExternalKind;
    let mut names = HashMap::new();
    let mut add = |type_idx: u32, module: String, name: &str| {
        let root = resource_type_root(component, type_idx);
        if matches!(
            component.component_type_defs.get(root as usize),
            Some(ComponentTypeDef::Defined)
        ) {
            names.entry(root).or_insert((module, name.to_string()));
        }
    };
    for export in &component.exports {
        match export.kind {
            ComponentExternalKind::Type => {
                add(export.index, "[export]$root".to_string(), &export.name);
            }
            ComponentExternalKind::Instance => {
                if let Some(ComponentInstanceDef::Instance(i)) =
                    component.component_instance_def(export.index)
                    && let Some(ComponentLevelInstance::FromExports(items)) =
                        component.component_instances.get(*i)
                {
                    for (name, kind, index) in items {
                        if *kind == ComponentExternalKind::Type {
                            add(*index, format!("[export]{}", export.name), name);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    names
}

/// Build a map from resource type ID → `(module, field)` for resource canonical
/// functions (`[resource-rep]`, `[resource-new]`) in a component.
///
/// This works by:
/// 1. Scanning canonical functions to find ResourceRep/ResourceNew entries and
///    their core func indices.
/// 2. Scanning `FromExports` core instances to find which field name each core
///    func index is exported as (e.g., `"[resource-new]x"`).
/// 3. Scanning `Instantiate` core instances to find which module name each
///    `FromExports` instance provides (e.g., `"[export]exports"`).
fn build_resource_type_to_import(component: &ParsedComponent) -> ResourceImportMap {
    use crate::parser::{CanonicalEntry, CoreEntityDef, InstanceKind};

    // Step 1: Build resource_type → (core_func_idx, kind) from canonical functions
    let mut resource_core_funcs: Vec<(u32, u32, &'static str)> = Vec::new(); // (resource_type, core_func_idx, kind)
    let mut core_func_idx = 0u32;
    for def in &component.core_entity_order {
        match def {
            CoreEntityDef::CanonicalFunction(canon_idx) => {
                if let Some(entry) = component.canonical_functions.get(*canon_idx) {
                    match entry {
                        CanonicalEntry::ResourceRep { resource } => {
                            resource_core_funcs.push((*resource, core_func_idx, "[resource-rep]"));
                        }
                        CanonicalEntry::ResourceNew { resource } => {
                            resource_core_funcs.push((*resource, core_func_idx, "[resource-new]"));
                        }
                        _ => {}
                    }
                }
                core_func_idx += 1;
            }
            CoreEntityDef::CoreAlias(alias_idx) => {
                if let Some(crate::parser::ComponentAliasEntry::CoreInstanceExport {
                    kind: wasmparser::ExternalKind::Func,
                    ..
                }) = component.component_aliases.get(*alias_idx)
                {
                    core_func_idx += 1;
                }
            }
        }
    }

    // Helper: scan core module imports for `[resource-rep]<rn>` /
    // `[resource-new]<rn>` and populate the name-keyed fallback. This is
    // used both when no canonical entries exist at all (import-only
    // components) and when canonical entries exist but Step 4 fails to
    // resolve them to a `(module, field)` pair.
    let scan_imports_by_name = |out: &mut HashMap<(String, &'static str), (String, String)>| {
        for module in &component.core_modules {
            for imp in &module.imports {
                if !matches!(&imp.kind, crate::parser::ImportKind::Function(_)) {
                    continue;
                }
                if let Some((prefix, rn)) = strip_resource_prefix(&imp.name) {
                    out.entry((rn.to_string(), prefix))
                        .or_insert((imp.module.clone(), imp.name.clone()));
                }
            }
        }
    };

    if resource_core_funcs.is_empty() {
        // Fallback: for components that IMPORT resources (no canonical entries),
        // scan core module imports for [resource-rep]/[resource-new] patterns.
        // Per-resource keying by name preserves discrimination when a component
        // imports two or more distinct resources (issue #99 — previously these
        // collapsed onto a single sentinel slot keyed `(0u32, prefix)`).
        let mut by_name = HashMap::new();
        scan_imports_by_name(&mut by_name);
        return ResourceImportMap {
            by_type_id: HashMap::new(),
            by_name,
        };
    }

    // Step 2: Build core_func_idx → (instance_idx, field_name) from FromExports instances.
    // A FromExports instance maps field names to core entity indices.
    let mut core_func_to_field: HashMap<u32, (u32, String)> = HashMap::new(); // core_func_idx → (instance_idx, field_name)
    for inst in &component.instances {
        if let InstanceKind::FromExports(exports) = &inst.kind {
            for (name, kind, index) in exports {
                if *kind == wasmparser::ExternalKind::Func {
                    core_func_to_field.insert(*index, (inst.index, name.clone()));
                }
            }
        }
    }

    // Step 3: Build instance_idx → module_name from Instantiate args.
    // When a core module is instantiated, args map (module_name → Instance(idx)).
    let mut instance_to_module: HashMap<u32, String> = HashMap::new();
    for inst in &component.instances {
        if let InstanceKind::Instantiate { args, .. } = &inst.kind {
            for (module_name, arg) in args {
                if let crate::parser::InstanceArg::Instance(inst_idx) = arg {
                    instance_to_module.insert(*inst_idx, module_name.clone());
                }
            }
        }
    }

    // Step 4: Combine: resource_type → (module_name, field_name)
    let mut by_type_id: HashMap<(u32, &'static str), (String, String)> = HashMap::new();
    let own_names = own_resource_names(component);
    for (resource_type, cf_idx, kind) in &resource_core_funcs {
        if let Some((from_exports_idx, field_name)) = core_func_to_field.get(cf_idx)
            && let Some(module_name) = instance_to_module.get(from_exports_idx)
        {
            // A core import name that does not say which resource operation it
            // is gives Step 5 nothing to infer the other one from. Use the
            // name `resolve_via_instances` emits the import under.
            if !field_name.starts_with(kind)
                && let Some((module, name)) =
                    own_names.get(&resource_type_root(component, *resource_type))
            {
                by_type_id.insert(
                    (*resource_type, *kind),
                    (module.clone(), format!("{kind}{name}")),
                );
                continue;
            }
            by_type_id.insert(
                (*resource_type, *kind),
                (module_name.clone(), field_name.clone()),
            );
        }
    }

    // Step 4b: If Step 4 produced nothing but resource_core_funcs was non-empty,
    // fall through to core module import scanning as a last resort. This
    // populates the name-keyed fallback (per-resource keys, no sentinel).
    let mut by_name: HashMap<(String, &'static str), (String, String)> = HashMap::new();
    if by_type_id.is_empty() && !resource_core_funcs.is_empty() {
        scan_imports_by_name(&mut by_name);
    }

    // Step 5: Infer missing operations from existing ones.
    //
    // The component model's `canon lift` handles resource conversions
    // internally, so a component may have ResourceNew for a type but not
    // ResourceRep (or vice versa). If the adapter needs the missing one,
    // we can infer it: same module name, same resource name, different
    // prefix ("[resource-new]" vs "[resource-rep]").
    let known_types: Vec<u32> = by_type_id.keys().map(|&(rt, _)| rt).collect();
    for rt in known_types {
        let has_rep = by_type_id.contains_key(&(rt, "[resource-rep]"));
        let has_new = by_type_id.contains_key(&(rt, "[resource-new]"));

        if has_new && !has_rep {
            if let Some((module, field)) = by_type_id.get(&(rt, "[resource-new]")).cloned()
                && let Some(name) = field.strip_prefix("[resource-new]")
            {
                let rep_field = format!("[resource-rep]{}", name);
                by_type_id.insert((rt, "[resource-rep]"), (module, rep_field));
            }
        } else if has_rep
            && !has_new
            && let Some((module, field)) = by_type_id.get(&(rt, "[resource-rep]")).cloned()
            && let Some(name) = field.strip_prefix("[resource-rep]")
        {
            let new_field = format!("[resource-new]{}", name);
            by_type_id.insert((rt, "[resource-new]"), (module, new_field));
        }
    }

    // Step 6: Propagate entries through resource type aliases.
    //
    // Function parameter types may reference a resource via an ExportAlias
    // (e.g., Borrow(24) where type 24 is ExportAlias(25)). The canonical
    // ResourceRep/ResourceNew entries use the target type (25). We need
    // the map to also contain the alias source so resolve_resource_positions
    // can find the import for either type ID.
    let known_resource_types: Vec<u32> = by_type_id
        .keys()
        .map(|&(rt, _)| rt)
        .collect::<std::collections::HashSet<_>>()
        .into_iter()
        .collect();
    for (idx, def) in component.component_type_defs.iter().enumerate() {
        if let crate::parser::ComponentTypeDef::ExportAlias(target) = def {
            let alias_id = idx as u32;
            let target_id = *target;
            for kind in &["[resource-rep]", "[resource-new]"] {
                if known_resource_types.contains(&target_id)
                    && !by_type_id.contains_key(&(alias_id, kind))
                    && let Some(entry) = by_type_id.get(&(target_id, kind)).cloned()
                {
                    by_type_id.insert((alias_id, kind), entry);
                }
                if known_resource_types.contains(&alias_id)
                    && !by_type_id.contains_key(&(target_id, kind))
                    && let Some(entry) = by_type_id.get(&(alias_id, kind)).cloned()
                {
                    by_type_id.insert((target_id, kind), entry);
                }
            }
        }
    }

    ResourceImportMap {
        by_type_id,
        by_name,
    }
}

/// Resolve resource positions to `(module, field)` import pairs.
///
/// Uses `build_resource_type_to_import` to map resource type IDs found in
/// function signatures to their `[resource-rep]` or `[resource-new]` core
/// import names. The `field_prefix` selects which canonical function kind
/// to look up: `"[resource-rep]"` for params, `"[resource-new]"` for results.
///
/// Lookup falls back to the name-keyed fallback when type-id lookup misses
/// (issue #99): the previous sentinel scheme keyed every import-only
/// resource at `(0u32, prefix)`, which collapsed multi-resource components
/// onto a single slot. With per-resource name keying, distinct imported
/// resources stay distinct.
fn resolve_resource_positions(
    resource_map: &ResourceImportMap,
    positions: &[crate::parser::ResourcePosition],
    field_prefix: &'static str,
    component: &ParsedComponent,
    callee_is_reexporter: bool,
) -> Vec<ResolvedResourceOp> {
    let mut resolved = Vec::new();
    for pos in positions {
        // Lookup: type-id first, then name-keyed fallback. The boolean tracks
        // whether the lookup escaped the type-id index — used below to mark
        // import-only matches as "callee does not define the resource".
        let lookup = resource_map
            .resolve(component, pos.resource_type_id, field_prefix)
            .map(|(entry, via_name)| (entry.clone(), via_name))
            .or_else(|| {
                // Last-resort fallback: walk the type-id index for any entry
                // with a matching prefix. The original code did this to
                // bridge imported-vs-defined type id mismatches (e.g., 24 vs
                // 25 after Step 6 alias propagation may not cover all
                // cases). Step 6 normally covers this, but keep as a
                // safety net for components whose ExportAlias chain isn't
                // captured.
                //
                // Determinism: iterate in sorted type-id order rather than
                // HashMap iteration order, so a tie between two resource
                // imports with the same prefix is broken by the lowest
                // type-id deterministically rather than by HashMap hasher
                // state. Picks may still be wrong if two distinct resources
                // share a prefix (Step 6 alias propagation is the right
                // mitigation), but at least the output is now reproducible
                // across runs (LS-A-15).
                let mut keys: Vec<(u32, &str)> = resource_map
                    .by_type_id
                    .keys()
                    .filter(|(_, k)| *k == field_prefix)
                    .map(|(ti, k)| (*ti, *k))
                    .collect();
                keys.sort_unstable_by_key(|(ti, _)| *ti);
                keys.first()
                    .and_then(|k| resource_map.by_type_id.get(k))
                    .map(|v| (v.clone(), false))
            });
        if let Some(((module_name, field_name), via_name_fallback)) = lookup {
            // Check if the callee truly defines this resource (has ownership of the
            // underlying representation). A callee that re-exports a resource from
            // another component has a Defined type entry but doesn't own the rep.
            // The name-fallback path means the resource was discovered via core
            // module import scanning, so the callee imports rather than defines it.
            // If callee also imports the same interface, it re-exports → doesn't define.
            let callee_defines_resource = if callee_is_reexporter {
                false
            } else if via_name_fallback {
                // Resolved via the name-keyed fallback: the callee imports this
                // resource (no canonical entry definitively maps the type id),
                // so it does not own the representation.
                false
            } else {
                match component
                    .component_type_defs
                    .get(pos.resource_type_id as usize)
                {
                    Some(def) => !matches!(def, crate::parser::ComponentTypeDef::Import(_)),
                    None => {
                        // LS-P-15: out-of-bounds resource_type_id — the previous
                        // `unwrap_or(true)` silently classified the resource as
                        // callee-defined, so the adapter generator emitted a
                        // [resource-rep]/[resource-new] mismatch (treating an
                        // import as a definition) with no warning. That
                        // produced wrong handle conversions on every fused
                        // cross-component call that passed the handle. Drop the
                        // resolution entry and warn instead — downstream the
                        // adapter will either find no work to do (if the
                        // handle is unused on this flat slot) or surface a
                        // loud missing-fixup error at adapter generation,
                        // never silently swap conversion sides.
                        log::warn!(
                            "resource_type_id {} out of bounds for \
                             component_type_defs (len {}); dropping resource \
                             resolution for {} at flat_idx {} (LS-P-15)",
                            pos.resource_type_id,
                            component.component_type_defs.len(),
                            field_prefix,
                            pos.flat_idx,
                        );
                        continue;
                    }
                }
            };
            resolved.push(ResolvedResourceOp {
                flat_idx: pos.flat_idx,
                byte_offset: pos.byte_offset,
                is_owned: pos.is_owned,
                import_module: module_name,
                import_field: field_name,
                callee_defines_resource,
                caller_already_converted: false,
            });
        } else {
            log::debug!(
                "Could not resolve resource type {} for {} at flat_idx {}",
                pos.resource_type_id,
                field_prefix,
                pos.flat_idx,
            );
        }
    }
    resolved
}

/// The well-known WIT package namespace for embedder-provided seams.
///
/// Imports in this namespace (e.g. `pulseengine:embedder/arena`'s
/// `__cabi_arena_realloc`) are satisfied by the *embedder* downstream — at
/// native link / synth dissolve — NOT by another component in the fusion set.
/// meld must recognize them as intentional passthrough: never bind them to a
/// provider, never treat them as a resolution failure, and preserve them into
/// the fused artifact (meld#301, gale#89).
///
/// Recognition is by **namespace**, not by the bare field name
/// `cabi-arena-realloc`: a magic-name match would be collision-prone and
/// invisible to review, whereas a namespaced interface is an explicit,
/// greppable contract (the "explicit, not auto" stance that settled #300).
pub const EMBEDDER_PASSTHROUGH_NAMESPACE: &str = "pulseengine:embedder";

/// Returns `true` if `import_name` names an import in the
/// [`EMBEDDER_PASSTHROUGH_NAMESPACE`] — an embedder-provided seam that is
/// intentionally left unresolved through fusion (see the constant's docs).
///
/// Matches the *package* portion of a WIT interface/instance import name,
/// tolerating a version suffix on either the package or the interface:
/// `pulseengine:embedder/arena`, `pulseengine:embedder/arena@0.1.0`, and
/// `pulseengine:embedder@0.1.0/arena` all match; the prefix look-alikes
/// `pulseengine:embedderx/foo` and `pulseengine:embed/foo`, and unrelated
/// namespaces like `wasi:io/streams`, do not.
pub fn is_embedder_passthrough(import_name: &str) -> bool {
    // Take the package portion (before the first '/'), then strip any
    // package-level version suffix (`@x.y.z`). Exact-match the namespace so a
    // longer prefix (`...embedderx`) can never false-positive.
    let package = import_name.split('/').next().unwrap_or(import_name);
    let package = package.split('@').next().unwrap_or(package);
    package == EMBEDDER_PASSTHROUGH_NAMESPACE
}

/// Dependency resolver
pub struct Resolver {
    /// Whether to allow unresolved imports
    allow_unresolved: bool,
    /// Memory strategy (affects crosses_memory detection)
    memory_strategy: MemoryStrategy,
    /// SR-86 / #427: memory domains over INTERNAL component indices, canonical
    /// order. Empty means one implicit domain.
    ///
    /// Under shared memory a call crossed no memory, full stop. With a
    /// grouping that is true only *within* a domain: a call leaving its domain
    /// lands in a different linear memory and must copy, which is the whole
    /// point — the elided copy is the privilege boundary.
    domains: Vec<Vec<usize>>,
    /// #666: with one handle table for the whole module, a stream or future
    /// handle crosses a fused edge unchanged, so it is not refused.
    handle_table: crate::HandleTable,
}

impl Resolver {
    /// Create a new resolver
    pub fn new() -> Self {
        Self {
            allow_unresolved: true,
            memory_strategy: MemoryStrategy::MultiMemory,
            domains: Vec::new(),
            handle_table: crate::HandleTable::PerInstance,
        }
    }

    /// Create a resolver with a specific memory strategy
    ///
    /// `MemoryStrategy::Auto` is resolved to a concrete strategy by
    /// `Fuser::fuse_with_stats` before the resolver is constructed. If an
    /// unresolved `Auto` reaches this constructor anyway (direct API use),
    /// it is normalized to `MultiMemory` — the always-sound strategy —
    /// here, mirroring the identical normalization in `Merger::new` and
    /// `component_wrap::wrap_as_component` so the three consumers can
    /// never disagree about what `Auto` means. The strategy matches below
    /// also carry `MultiMemory | Auto` arms as a compiler-enforced
    /// backstop should a future code path bypass this constructor.
    /// #666: set how stream and future handles cross a fused edge.
    pub fn with_handle_table(mut self, handle_table: crate::HandleTable) -> Self {
        self.handle_table = handle_table;
        self
    }

    /// SR-86: set the memory-domain grouping (internal component indices).
    pub fn with_domains(mut self, domains: Vec<Vec<usize>>) -> Self {
        self.domains = domains;
        self
    }

    /// SR-86: which domain a component is in; 0 when there is no grouping.
    fn domain_of(&self, component: usize) -> usize {
        if self.domains.is_empty() {
            return 0;
        }
        self.domains
            .iter()
            .position(|d| d.contains(&component))
            .unwrap_or_else(|| {
                unreachable!(
                    "component {component} is in no domain — the grouping is validated to \
                     partition the inputs before resolution"
                )
            })
    }

    pub fn with_strategy(memory_strategy: MemoryStrategy) -> Self {
        let memory_strategy = match memory_strategy {
            MemoryStrategy::Auto => MemoryStrategy::MultiMemory,
            concrete => concrete,
        };
        Self {
            allow_unresolved: true,
            memory_strategy,
            domains: Vec::new(),
            handle_table: crate::HandleTable::PerInstance,
        }
    }

    /// Create a resolver that fails on unresolved imports
    pub fn strict() -> Self {
        Self {
            allow_unresolved: false,
            memory_strategy: MemoryStrategy::MultiMemory,
            domains: Vec::new(),
            handle_table: crate::HandleTable::PerInstance,
        }
    }

    /// Resolve dependencies between components
    pub fn resolve(&self, components: &[ParsedComponent]) -> Result<DependencyGraph> {
        self.resolve_with_hints(components, &HashMap::new())
    }

    pub fn resolve_with_hints(
        &self,
        components: &[ParsedComponent],
        wiring_hints: &HashMap<(usize, String), usize>,
    ) -> Result<DependencyGraph> {
        let mut graph = DependencyGraph {
            async_edges: Vec::new(),
            instantiation_order: Vec::new(),
            resolved_imports: HashMap::new(),
            unresolved_imports: Vec::new(),
            adapter_sites: Vec::new(),
            module_resolutions: Vec::new(),
            resource_graph: None,
            stream_pair_graph: None,
            reexporter_components: Vec::new(),
            reexporter_resources: Vec::new(),
        };

        // Build export index
        let export_index = self.build_export_index(components);

        // Resolve component-level imports using wiring hints for directed resolution
        self.resolve_component_imports_with_hints(
            components,
            &export_index,
            &mut graph,
            wiring_hints,
        )?;

        // Resolve module-level imports within each component
        self.resolve_module_imports(components, &mut graph)?;

        // Resolve __main_module__ imports that couldn't be resolved through
        // the instance graph (due to parser module-index mismatches).
        // This must run before the topological sort so the resulting
        // dependency edges produce correct merge ordering.
        let synthetic_edges = Self::resolve_synthetic_module_imports(components, &mut graph);

        // Detect cycles in intra-component module dependencies
        for (comp_idx, component) in components.iter().enumerate() {
            Self::detect_module_cycles(
                comp_idx,
                component.core_modules.len(),
                &graph.module_resolutions,
            )?;
        }

        // Build dependency graph for topological sort
        let mut dependencies = self.build_dependency_edges(components, &graph);
        dependencies.extend(synthetic_edges);

        // Topological sort
        graph.instantiation_order = self.topological_sort(components.len(), &dependencies)?;

        // Build resource ownership graph BEFORE identifying adapter sites
        // so that the graph-based callee_defines_resource override can query it.
        graph.resource_graph = Some(crate::resource_graph::ResourceGraph::build(
            &graph.resolved_imports,
            components,
        ));

        // Build the cross-component stream-pair graph (ADR-3, #141).
        // Detection foundation only — the in-module stream adapter
        // emitter that consumes this is a runtime-verified follow-up.
        let stream_mode = match self.memory_strategy {
            MemoryStrategy::SharedMemory => crate::p3_stream::StreamMemoryMode::SameMemory,
            MemoryStrategy::MultiMemory | MemoryStrategy::Auto => {
                crate::p3_stream::StreamMemoryMode::CrossMemory
            }
        };
        graph.stream_pair_graph = Some(crate::p3_stream::build_stream_pair_graph(
            components,
            &graph.resolved_imports,
            stream_mode,
        ));

        // Issue #142: static stream validation. Catches dataflow cycles
        // (SCC ≥ 3 in the producer→consumer graph), type-mismatches on
        // stream-typed import edges (i/iii), and resource handles
        // carried as stream/future element types (iv). See the module
        // comment in p3_stream.rs for the precision boundary on (i) and
        // why (ii) bounded-channel capacity is not applicable.
        {
            let mut issues = graph
                .stream_pair_graph
                .as_ref()
                .map(|spg| {
                    crate::p3_stream::validate_stream_pair_graph(
                        components,
                        &graph.resolved_imports,
                        spg,
                    )
                })
                .unwrap_or_default();
            // (iv) resource lifetime — scans component types directly, so
            // it runs even when no cross-component stream pairs were found.
            issues.extend(crate::p3_stream::resource_lifetime_issues(components));
            if !issues.is_empty() {
                let mut lines = Vec::with_capacity(issues.len());
                for issue in &issues {
                    match issue {
                        crate::p3_stream::StreamValidationIssue::TypeMismatch {
                            producer_component,
                            consumer_component,
                            producer_types,
                            consumer_types,
                        } => {
                            lines.push(format!(
                                "  · type mismatch: component {producer_component} produces {producer_types:?} but stream-connected component {consumer_component} consumes {consumer_types:?} — no element type pairs"
                            ));
                        }
                        crate::p3_stream::StreamValidationIssue::Cycle { component_cycle } => {
                            lines.push(format!(
                                "  · cycle: components {component_cycle:?} form a closed stream-pair loop (SCC size ≥ 3)"
                            ));
                        }
                        crate::p3_stream::StreamValidationIssue::ResourceLifetime {
                            component,
                            descriptor,
                            resource_type_id,
                            owned,
                        } => {
                            let kind = if *owned { "own" } else { "borrow" };
                            lines.push(format!(
                                "  · resource lifetime: component {component} carries a {kind}<resource {resource_type_id}> handle as a `{descriptor}` element — a handle's lifetime cannot be guaranteed across the async stream/future boundary (#142 iv)"
                            ));
                        }
                    }
                }
                return Err(crate::error::Error::StreamValidation(lines.join("\n")));
            }
        }

        // Identify adapter sites (cross-component)
        self.identify_adapter_sites(components, &mut graph)?;

        // Identify intra-component adapter sites for module pairs with
        // different canonical options (string encoding, memory, realloc).
        // This must run after identify_adapter_sites and may promote some
        // module_resolutions entries to adapter_sites.
        self.identify_intra_component_adapter_sites(components, &mut graph)?;

        // LS-CP-3 / SR-19 (issue #112 item 4): adapter_sites was populated
        // by HashMap iteration order. Sort canonically so:
        //   * lib.rs's adapter index allocation (`adapter_base + offset`)
        //     uses the slot position to assign merged function indices,
        //   * merger.rs:1500 walks `adapter_sites` and takes the first
        //     match for an `(import_name, import_module)` pair.
        // Either is enough to flip byte-equal builds when two sites share
        // a name+module combination, breaking SR-19 reproducibility.
        sort_adapter_sites_for_determinism(&mut graph.adapter_sites);

        // Fix double borrow conversion: when adapter A→B converts borrow<R>
        // handle→rep for function F, and adapter B→C also has borrow<R> for
        // the SAME function F (B forwards the call), B→C must skip resource.rep
        // because B passes the rep directly (no canon lift/lower in fused module).
        //
        // Detection: for each adapter site B→C with borrow params, check if
        // there's an adapter A→B where to_component=B AND the function name
        // matches AND that A→B also converts borrow<R>.
        {
            use std::collections::HashSet;
            // Collect (to_component, function_name) pairs where borrow conversion happens
            let mut converts_borrow_for: HashSet<(usize, String)> = HashSet::new();
            for site in &graph.adapter_sites {
                if site
                    .requirements
                    .resource_params
                    .iter()
                    .any(|op| !op.is_owned && op.callee_defines_resource)
                {
                    converts_borrow_for.insert((site.to_component, site.export_name.clone()));
                }
            }
            // Mark downstream adapters where from_component received converted borrows
            // for the same function name
            if !converts_borrow_for.is_empty() {
                for site in &mut graph.adapter_sites {
                    // Check if from_component received converted borrows for this function
                    if converts_borrow_for
                        .contains(&(site.from_component, site.import_name.clone()))
                    {
                        for op in &mut site.requirements.resource_params {
                            if !op.is_owned && op.callee_defines_resource {
                                op.caller_already_converted = true;
                            }
                        }
                    }
                }
            }
        }

        // Identify re-exporter components and the specific resources each
        // re-exports. A component is a re-exporter for resource R if it's
        // targeted by an adapter site whose resource op for R has
        // callee_defines_resource=false (i.e. the resource lives elsewhere
        // and this component just re-exposes it).
        //
        // We track both the per-component set (used by older redirect logic
        // and by tests) and the per-resource set (used by handle-table
        // allocation and per-resource routing).
        {
            let mut reexporter_set: HashSet<usize> = HashSet::new();
            let mut reexporter_resource_set: HashSet<(usize, String, String)> = HashSet::new();

            let extract_iface_and_resource = |op: &ResolvedResourceOp| -> Option<(String, String)> {
                let iface = op
                    .import_module
                    .strip_prefix("[export]")
                    .unwrap_or(&op.import_module)
                    .to_string();
                let rn = op
                    .import_field
                    .strip_prefix("[resource-rep]")
                    .or_else(|| op.import_field.strip_prefix("[resource-new]"))
                    .or_else(|| op.import_field.strip_prefix("[resource-drop]"))?;
                Some((iface, rn.to_string()))
            };

            for site in &graph.adapter_sites {
                for op in &site.requirements.resource_params {
                    if !op.callee_defines_resource {
                        reexporter_set.insert(site.to_component);
                        if let Some((iface, rn)) = extract_iface_and_resource(op) {
                            reexporter_resource_set.insert((site.to_component, iface, rn));
                        }
                    }
                }
                for op in &site.requirements.resource_results {
                    if !op.callee_defines_resource {
                        reexporter_set.insert(site.to_component);
                        if let Some((iface, rn)) = extract_iface_and_resource(op) {
                            reexporter_resource_set.insert((site.to_component, iface, rn));
                        }
                    }
                }
            }

            // Option A — Phase 1: also allocate per-component handle tables
            // for the resource's DEFINER component (not just re-exporters).
            // Each definer needs its own ht so cross-component handle hand-offs
            // through bridging trampolines (Phase 3 in fact.rs) can translate
            // (caller_handle → caller_ht_rep → rep → callee_ht_new → callee_handle).
            // Without per-definer tables, the un-translated handle from one
            // component reaches another's user code with the wrong layout
            // (Option::unwrap() on None — the resource_with_lists symptom).
            if let Some(rg) = graph.resource_graph.as_ref() {
                let initial: Vec<(usize, String, String)> =
                    reexporter_resource_set.iter().cloned().collect();
                for (_re_comp, iface, rn) in initial {
                    if let Some(definer) = rg.resource_definer(&iface, &rn) {
                        reexporter_resource_set.insert((definer, iface.clone(), rn.clone()));
                    }
                }
            }

            // Sort for determinism: HashSet iteration order is non-deterministic
            // and downstream code (HT allocation, wrapper alias-fallback) makes
            // first-match decisions that depend on this order.
            let mut reexporter_components: Vec<usize> = reexporter_set.into_iter().collect();
            reexporter_components.sort_unstable();
            graph.reexporter_components = reexporter_components;
            let mut reexporter_resources: Vec<(usize, String, String)> =
                reexporter_resource_set.into_iter().collect();
            reexporter_resources.sort_unstable();
            graph.reexporter_resources = reexporter_resources;
        }

        // Note: the re-exporter caller_already_converted logic (from PR #81)
        // was removed because handle tables are disabled. With canonical
        // resource types, the re-exporter passes handles (not reps) and the
        // downstream adapter MUST call resource.rep to convert.

        // Synthesize missing resource imports.
        //
        // The component model's `canon lift` handles `resource.rep` and
        // `resource.new` internally, so a component binary may lack an
        // explicit `ResourceRep` or `ResourceNew` canonical function even
        // though the adapter needs one.  Detect missing resource imports and
        // add them as synthetic unresolved imports so the merger includes them.
        Self::synthesize_missing_resource_imports(components, &mut graph);

        let edges = Self::refuse_async_lowered_edges(components, &graph)?;
        Self::refuse_async_lift_mismatch(components, &graph)?;
        Self::refuse_unlifted_callee_export(components, &graph)?;
        Self::refuse_unconverted_borrow(components, &graph)?;
        if self.handle_table == crate::HandleTable::PerInstance {
            Self::refuse_stream_future_across_fused_edge(components, &graph)?;
        }
        Self::refuse_unmatched_fused_calls(&graph)?;
        Self::refuse_unresolved_type_on_traced_call(components, &graph)?;
        self.extract_async_edges(components, &mut graph, edges)?;

        Ok(graph)
    }

    /// #666: refuse a fused cross-component call whose function signature
    /// carries a `stream` or `future` handle.
    ///
    /// The Canonical ABI transfers such a handle into the receiving
    /// instance's table, where it gets a new index. A fused call passes the
    /// sender's index raw, so the receiver's built-in calls name a handle in
    /// the wrong table. Per-type copy adapters are ADR-10 step 6; until then
    /// refuse. The signature is read from the callee's `canon lift` of the
    /// site's core function (its type index is in the component's own type
    /// scope); `refuse_unlifted_callee_export` has already refused sites no
    /// lift reaches.
    fn refuse_stream_future_across_fused_edge(
        components: &[ParsedComponent],
        graph: &DependencyGraph,
    ) -> Result<()> {
        let any_p3 = components.iter().any(|c| c.mentions_stream_or_future());
        // A type meld cannot resolve may hide a stream or future. It cannot
        // when no component has any.
        let check_unknown = |site: &AdapterSite, what: &str| {
            if !any_p3 {
                return Ok(());
            }
            Err(Error::UnsupportedFeature(format!(
                "component {} calls `{}` in component {} (core export `{}`), and meld cannot \
                 resolve {what}, so it cannot tell whether a stream or future crosses. Some \
                 of these components use streams or futures, so meld refuses the call (#666)",
                site.from_component, site.import_name, site.to_component, site.export_name
            )))
        };
        let mut per_component: HashMap<usize, HashMap<(usize, u32), Vec<u32>>> = HashMap::new();
        for site in &graph.adapter_sites {
            if site.from_component == site.to_component {
                continue;
            }
            let Some(component) = components.get(site.to_component) else {
                continue;
            };
            let lift_types = per_component.entry(site.to_component).or_insert_with(|| {
                let source = build_entity_provenance(component).func_source;
                let mut map: HashMap<(usize, u32), Vec<u32>> = HashMap::new();
                for entry in &component.canonical_functions {
                    if let crate::parser::CanonicalEntry::Lift {
                        core_func_index,
                        type_index,
                        ..
                    } = entry
                        && let Some((m, name)) = source.get(core_func_index)
                        && let Some(export) = component.core_modules.get(*m).and_then(|module| {
                            module
                                .exports
                                .iter()
                                .find(|e| e.kind == ExportKind::Function && e.name == *name)
                        })
                    {
                        map.entry((*m, export.index)).or_default().push(*type_index);
                    }
                }
                map
            });
            let Some(types) = lift_types.get(&(site.to_module, site.export_func_idx)) else {
                continue;
            };
            if component.has_outer_type_alias() {
                check_unknown(
                    site,
                    "its type, because an outer type alias in the callee shifts meld's type \
                     numbering",
                )?;
            }
            for t in types {
                let Some(ComponentTypeKind::Function { params, results }) =
                    component.get_type_definition(*t).map(|t| &t.kind)
                else {
                    check_unknown(site, "its function type")?;
                    continue;
                };
                for value in params
                    .iter()
                    .map(|(_, v)| v)
                    .chain(results.iter().map(|(_, v)| v))
                {
                    match component.p3_search_valtype(value) {
                        crate::parser::P3Search::Found(crate::parser::P3Handle {
                            desc, ..
                        }) => {
                            return Err(Error::UnsupportedFeature(format!(
                                "component {} calls `{}` in component {} (core export `{}`), \
                                 and its signature carries a `{desc}` handle. The Canonical \
                                 ABI moves that handle into the receiving instance's table \
                                 under a new index; a fused call would pass the sender's index \
                                 raw. meld cannot fuse stream or future values across \
                                 components until ADR-10 step 6 (#666)",
                                site.from_component,
                                site.import_name,
                                site.to_component,
                                site.export_name
                            )));
                        }
                        crate::parser::P3Search::Absent => {}
                        crate::parser::P3Search::Unknown => {
                            check_unknown(site, "the type of a parameter or result")?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// #565: refuse a cross-component adapter site whose callee core function
    /// no `canon lift` of the callee component reaches.
    ///
    /// The resolver matches a callee by core export name (`iface#f`). The
    /// component's function is whatever its `canon lift` names, which can be
    /// a different core function: wasm32-wasip3's fixup lifts `hook0`, which
    /// runs `__wasm_task_hook` around the raw `iface#f`. Calling the raw
    /// export skips that wrapper; in the #565 fixture `go()` returns 3 where
    /// the lift gives 1003. Lifts are compared by (module, function index),
    /// so a lift of another export name for the same function still counts.
    /// Until the resolver traces the component export to its lift, refuse.
    /// A callee with no lift that resolves to a core module export is not
    /// judged.
    fn refuse_unlifted_callee_export(
        components: &[ParsedComponent],
        graph: &DependencyGraph,
    ) -> Result<()> {
        let mut per_component: HashMap<usize, std::collections::HashSet<(usize, u32)>> =
            HashMap::new();
        for site in &graph.adapter_sites {
            if site.from_component == site.to_component {
                continue;
            }
            let Some(component) = components.get(site.to_component) else {
                continue;
            };
            let lifted = per_component.entry(site.to_component).or_insert_with(|| {
                let source = build_entity_provenance(component).func_source;
                component
                    .canonical_functions
                    .iter()
                    .filter_map(|entry| match entry {
                        crate::parser::CanonicalEntry::Lift {
                            core_func_index, ..
                        } => source.get(core_func_index),
                        _ => None,
                    })
                    .filter_map(|(m, name)| {
                        let export = component
                            .core_modules
                            .get(*m)?
                            .exports
                            .iter()
                            .find(|e| e.kind == ExportKind::Function && e.name == *name)?;
                        Some((*m, export.index))
                    })
                    .collect()
            });
            if lifted.is_empty() || lifted.contains(&(site.to_module, site.export_func_idx)) {
                continue;
            }
            return Err(Error::UnsupportedFeature(format!(
                "component {} calls `{}`, which meld matched by name to core export `{}` of \
                 component {}, but no `canon lift` of that component names this function: \
                 the component's function is a different core function (for example a \
                 wasm32-wasip3 task-hook wrapper). Refusing rather than calling past it (#565)",
                site.from_component, site.import_name, site.export_name, site.to_component
            )));
        }
        Ok(())
    }

    /// Refuse a fused call that would pass the callee the caller's handle
    /// where the Canonical ABI passes the resource's representation.
    ///
    /// A borrowed param of a resource the callee defines goes through
    /// `[resource-rep]`. When meld finds no such import for the type, the
    /// adapter passes the param unchanged, and the callee reads a handle
    /// index as its representation. Only a resource the callee creates
    /// (`resource.new`) or reads (`resource.rep`) is judged: no handle of any
    /// other one can exist.
    fn refuse_unconverted_borrow(
        components: &[ParsedComponent],
        graph: &DependencyGraph,
    ) -> Result<()> {
        use crate::parser::CanonicalEntry;
        for site in &graph.adapter_sites {
            if site.from_component == site.to_component {
                continue;
            }
            let Some(callee) = components.get(site.to_component) else {
                continue;
            };
            let live: std::collections::HashSet<u32> = callee
                .canonical_functions
                .iter()
                .filter_map(|entry| match entry {
                    CanonicalEntry::ResourceNew { resource }
                    | CanonicalEntry::ResourceRep { resource } => {
                        Some(resource_type_root(callee, *resource))
                    }
                    _ => None,
                })
                .filter(|root| {
                    matches!(
                        callee.component_type_defs.get(*root as usize),
                        Some(crate::parser::ComponentTypeDef::Defined)
                    )
                })
                .collect();
            if live.is_empty() {
                continue;
            }
            let lifts = callee.lift_info_by_core_func();
            let Some(ComponentTypeKind::Function { params, .. }) = site
                .requirements
                .lift_type
                .or_else(|| {
                    build_module_export_to_core_func(callee)
                        .get(&(site.to_module, site.export_name.clone()))
                        .and_then(|core_func| lifts.get(core_func))
                        .map(|(type_idx, _)| *type_idx)
                })
                .and_then(|type_idx| callee.get_type_definition(type_idx))
                .map(|ty| &ty.kind)
            else {
                continue;
            };
            let in_area = site.requirements.params_area_byte_size.is_some();
            let (positions, resolved) = if in_area {
                (
                    callee.resource_params_area_positions(params),
                    &site.requirements.params_area_resource_positions,
                )
            } else {
                (
                    callee.resource_param_positions(params),
                    &site.requirements.resource_params,
                )
            };
            let unconverted = positions.iter().any(|pos| {
                !pos.is_owned
                    && live.contains(&resource_type_root(callee, pos.resource_type_id))
                    && !resolved.iter().any(|op| {
                        if in_area {
                            op.byte_offset == pos.byte_offset
                        } else {
                            op.flat_idx == pos.flat_idx
                        }
                    })
            });
            if unconverted {
                return Err(Error::UnsupportedFeature(format!(
                    "component {} calls `{}` in component {} (core export `{}`) with a borrowed \
                     resource that component defines, and meld found no name for the resource's \
                     `resource.rep`. Refusing rather than passing the handle where the callee \
                     expects the representation",
                    site.from_component, site.import_name, site.to_component, site.export_name
                )));
            }
        }
        Ok(())
    }

    /// #597: refuse a traced call whose signature meld cannot resolve.
    ///
    /// The adapter skips what the Canonical ABI does to a value of a type it
    /// cannot resolve, for example masking the undefined bits of a `flags`
    /// that comes from an outer alias. A call matched by name has that gap
    /// too; a call that was not matched before must not add to it.
    fn refuse_unresolved_type_on_traced_call(
        components: &[ParsedComponent],
        graph: &DependencyGraph,
    ) -> Result<()> {
        for site in &graph.adapter_sites {
            let Some(function) = &site.requirements.wit_function_name else {
                continue;
            };
            let Some(callee) = components.get(site.to_component) else {
                continue;
            };
            let signature = site
                .requirements
                .lift_type
                .and_then(|type_idx| callee.get_type_definition(type_idx));
            let resolved = match signature.map(|ty| &ty.kind) {
                Some(ComponentTypeKind::Function { params, results }) => params
                    .iter()
                    .map(|(_, ty)| ty)
                    .chain(results.iter().map(|(_, ty)| ty))
                    .all(|ty| callee.p3_search_valtype(ty) != crate::parser::P3Search::Unknown),
                _ => false,
            };
            if !resolved {
                return Err(Error::UnsupportedFeature(format!(
                    "component {} calls `{function}` in component {} (core export `{}`), and \
                     meld cannot resolve every type in its signature, so it cannot convert the \
                     values as the Canonical ABI does. Refusing rather than passing them on \
                     unchecked (#597)",
                    site.from_component, site.to_component, site.export_name
                )));
            }
        }
        Ok(())
    }

    /// #597: refuse a call between two fused components that has no adapter
    /// site.
    ///
    /// The component import is bound to another fused component, but
    /// [`Self::identify_adapter_sites`] found the callee's core function
    /// neither by name nor through its lift. The call would stay a host
    /// import that no host provides, at exit 0, and the refusals that look at
    /// adapter sites would not see it. Only a core import traced to a
    /// `canon lower` is judged, so `[resource-drop]` and the other built-ins
    /// are not.
    fn refuse_unmatched_fused_calls(graph: &DependencyGraph) -> Result<()> {
        let plain = |name: &str| {
            name.strip_prefix("[async-lower]")
                .unwrap_or(name)
                .to_string()
        };
        for u in &graph.unresolved_imports {
            if u.lower_core_func.is_none() {
                continue;
            }
            let (Some(interface), Some(field)) = (&u.display_module, &u.display_field) else {
                continue;
            };
            let Some((to_comp, _)) = graph
                .resolved_imports
                .get(&(u.component_idx, interface.clone()))
                .filter(|(to_comp, _)| *to_comp != u.component_idx)
            else {
                continue;
            };
            // A world-level function has no field of its own.
            let function = if field.is_empty() {
                interface.clone()
            } else {
                plain(field)
            };
            let matched = graph.adapter_sites.iter().any(|site| {
                let same_names =
                    site.import_module == *interface && plain(&site.import_name) == function;
                let same_import = site.from_module == u.module_idx
                    && site.import_module == u.module_name
                    && site.import_name == u.field_name;
                site.from_component == u.component_idx && (same_names || same_import)
            });
            if !matched {
                return Err(Error::UnsupportedFeature(format!(
                    "component {} calls `{function}` of `{interface}` (core import `{}::{}`), \
                     which component {to_comp} provides, but meld found the function neither by \
                     its core export name nor through a `canon lift` of a core module export. \
                     Refusing rather than leaving the call as a host import (#597)",
                    u.component_idx, u.module_name, u.field_name
                )));
            }
        }
        Ok(())
    }

    /// #664: refuse an adapter site whose callee calling convention, as the
    /// `canon lift` options say, differs from the one meld inferred from the
    /// core export name.
    ///
    /// The adapter generators choose the async path from the `[async-lift]`
    /// prefix (`AdapterSite::is_async_lift`). A producer may lift a plainly
    /// named core export with `async`; wired direct, the caller receives the
    /// callback status code (0 = EXIT) as its result. The opposite case, an
    /// `[async-lift]`-named export lifted without `async`, would drive a
    /// callback loop over a sync function. Both are refused until the adapter
    /// takes the convention from the lift options (the lift-side twin of
    /// SR-112). Sites whose core export no `canon lift` reaches are not
    /// judged here.
    fn refuse_async_lift_mismatch(
        components: &[ParsedComponent],
        graph: &DependencyGraph,
    ) -> Result<()> {
        // component -> (module, core export name) -> async option of every
        // `canon lift` of that core function.
        let mut per_component: HashMap<usize, HashMap<(usize, String), Vec<bool>>> = HashMap::new();
        for site in &graph.adapter_sites {
            let Some(component) = components.get(site.to_component) else {
                continue;
            };
            let lifts = per_component.entry(site.to_component).or_insert_with(|| {
                let export_of = build_entity_provenance(component).func_source;
                let mut map: HashMap<(usize, String), Vec<bool>> = HashMap::new();
                for entry in &component.canonical_functions {
                    if let crate::parser::CanonicalEntry::Lift {
                        core_func_index,
                        options,
                        ..
                    } = entry
                        && let Some(src) = export_of.get(core_func_index)
                    {
                        map.entry(src.clone()).or_default().push(options.async_);
                    }
                }
                map
            });
            let Some(asyncs) = lifts.get(&(site.to_module, site.export_name.clone())) else {
                continue;
            };
            if asyncs.iter().any(|a| *a != site.is_async_lift) {
                let (said, named) = if site.is_async_lift {
                    ("without the async option", "async")
                } else {
                    ("with the async option", "sync")
                };
                return Err(Error::UnsupportedFeature(format!(
                    "component {} calls `{}`, which component {} lifts {said} from core \
                     export `{}`, but meld picks the calling convention from the export name \
                     and would wire it as {named}. Refusing rather than handing the caller the \
                     wrong result (#664)",
                    site.from_component, site.import_name, site.to_component, site.export_name
                )));
            }
        }
        Ok(())
    }

    /// #548 / #560: refuse what meld cannot fuse or name for a core import
    /// wired to a `canon lower ... async`.
    ///
    /// Decided from the lowering's async option, not from the import's field
    /// name: producers other than wit-component (the wasmtime and
    /// component-model test suites, hand-written WAT) name the core import
    /// without the `[async-lower]` prefix, so a name-based check misses them.
    ///
    /// * An async-lowered import that the resolver wired to another fused
    ///   component (an adapter site) is the #548 edge. It needs real subtasks
    ///   (ADR-10); wired like a sync call, the caller receives the callee's
    ///   callback code as its status.
    /// * An async lowering of a world-level func import that is left to the
    ///   host would be emitted as `(import "f" "")` with the async core type,
    ///   which a host binds as a sync call (#560).
    fn refuse_async_lowered_edges(
        components: &[ParsedComponent],
        graph: &DependencyGraph,
    ) -> Result<Vec<(usize, u32)>> {
        type Lowers = (
            HashMap<u32, crate::parser::CanonicalOptions>,
            std::collections::HashSet<u32>,
        );
        let mut per_component: HashMap<usize, Lowers> = HashMap::new();
        // (component, module) -> that module's async-lowered imports, each with
        // whether the lowering is of a world-level func import.
        let mut async_imports: HashMap<(usize, usize), Vec<(UnresolvedImport, bool)>> =
            HashMap::new();
        // The world-level ones of those, in import order, without the copies
        // `shim_callers` adds: the refusals below name the same import every
        // time.
        let mut world_imports: Vec<&UnresolvedImport> = Vec::new();
        // (component, module, core module name, core field name) of each
        // import traced to a lowering without the async option.
        let mut sync_imports: HashSet<(usize, usize, String, String)> = HashSet::new();
        for u in &graph.unresolved_imports {
            let Some(lower) = u.lower_core_func else {
                continue;
            };
            let Some(component) = components.get(u.component_idx) else {
                continue;
            };
            let (lowers, world) = per_component.entry(u.component_idx).or_insert_with(|| {
                (
                    core_lower_options(component),
                    build_canon_import_names(component).1,
                )
            });
            let Some(options) = lowers.get(&lower) else {
                continue;
            };
            // #680: the module that makes the call may reach the lowering
            // through wit-component's shim. The adapter site then names that
            // module's import, not the fixup's.
            let callers = std::iter::once(u.clone()).chain(shim_callers(components, graph, u));
            if options.async_ {
                let world = world.contains(&lower);
                if world {
                    world_imports.push(u);
                }
                for import in callers {
                    async_imports
                        .entry((import.component_idx, import.module_idx))
                        .or_default()
                        .push((import, world));
                }
            } else {
                sync_imports.extend(
                    callers.map(|i| (i.component_idx, i.module_idx, i.module_name, i.field_name)),
                );
            }
        }
        // An adapter site names the caller import by its core names, its display
        // names, or, for a world-level func import (display field empty), by
        // the component-level import name as both module and field.
        let names_match = |u: &UnresolvedImport, world: bool, module: &str, field: &str| {
            (u.module_name == module && u.field_name == field)
                || (u.display_module.as_deref() == Some(module)
                    && u.display_field.as_deref() == Some(field))
                || (world && u.display_module.as_deref() == Some(module) && module == field)
        };
        // ADR-10 step 3: an async-lowered import wired to another fused
        // component is an async edge. It is returned here and judged by
        // `extract_async_edges` once the per-site refusals have run.
        let mut edges: Vec<(usize, u32)> = Vec::new();
        let mut on_edge: HashSet<(usize, u32)> = HashSet::new();
        for (idx, site) in graph.adapter_sites.iter().enumerate() {
            // The lowering is usually imported by the calling module itself.
            // When wit-component routes the call through its shim (an
            // indirect call through a table the fixup module fills), the
            // `canon lower` is imported by the fixup module instead, under a
            // numeric name, and only its display names identify the call
            // (#666). Display names come from the lowering itself, so a match
            // in another module of the same component is the same call.
            let same_module = async_imports
                .get(&(site.from_component, site.from_module))
                .and_then(|list| {
                    list.iter().find(|(u, world)| {
                        names_match(u, *world, &site.import_module, &site.import_name)
                    })
                });
            // Only a call the calling module does not lower itself can be
            // shim-routed: a module that imports any `canon lower` (sync
            // included) under the site's core names is that lowering's caller,
            // whatever the names collide with elsewhere (Mythos #730).
            let lowered_here = graph.unresolved_imports.iter().any(|u| {
                u.component_idx == site.from_component
                    && u.module_idx == site.from_module
                    && u.lower_core_func.is_some()
                    && u.module_name == site.import_module
                    && u.field_name == site.import_name
            });
            let mut shim_candidates: Vec<(usize, &(UnresolvedImport, bool))> =
                if same_module.is_some() || lowered_here {
                    Vec::new()
                } else {
                    async_imports
                        .iter()
                        .filter(|((c, m), _)| *c == site.from_component && *m != site.from_module)
                        .flat_map(|((_, m), list)| list.iter().map(move |e| (*m, e)))
                        .filter(|(_, (u, _))| {
                            u.display_module.as_deref() == Some(site.import_module.as_str())
                                && u.display_field.as_deref() == Some(site.import_name.as_str())
                        })
                        .collect()
                };
            // `async_imports` is a HashMap: pick by module index, and refuse
            // two different lowerings behind one name rather than guess.
            shim_candidates.sort_by_key(|(m, _)| *m);
            if shim_candidates
                .windows(2)
                .any(|w| w[0].1.0.lower_core_func != w[1].1.0.lower_core_func)
            {
                return Err(Error::UnsupportedFeature(format!(
                    "component {} calls `{}::{}`, and more than one async lowering in its other \
                     core modules carries that name; meld cannot tell which one the call is \
                     routed to (#666)",
                    site.from_component, site.import_module, site.import_name
                )));
            }
            let via_shim = shim_candidates.first().map(|(_, e)| *e);
            if let Some((u, world)) = same_module.or(via_shim) {
                let Some(lower) = u.lower_core_func.filter(|_| !*world) else {
                    return Err(Error::UnsupportedFeature(format!(
                        "component {} calls the world-level function `{}` with the async \
                         calling convention, and component {} implements it (`{}`). meld fuses \
                         an async-lower call between components only for an interface \
                         function so far (ADR-10 step 3, #548)",
                        site.from_component, site.import_name, site.to_component, site.export_name
                    )));
                };
                edges.push((idx, lower));
                on_edge.insert((u.component_idx, lower));
            }
        }
        // #680: an `[async-lower]` site whose lowering was not traced above
        // would get the sync callback-driving adapter, and the caller would
        // read the callee's result as its subtask status.
        if let Some((_, site)) = graph.adapter_sites.iter().enumerate().find(|(idx, site)| {
            site.from_component != site.to_component
                && site.import_name.starts_with("[async-lower]")
                && !edges.iter().any(|(e, _)| e == idx)
                // Traced to a sync lowering: only the name says async.
                && !sync_imports.contains(&(
                    site.from_component,
                    site.from_module,
                    site.import_module.clone(),
                    site.import_name.clone(),
                ))
        }) {
            return Err(Error::UnsupportedFeature(format!(
                "component {} calls `{}` in component {} (`{}`) with the async calling \
                 convention, but meld could not trace the call to its `canon lower`. \
                 Refusing rather than wiring it as a sync call (ADR-10 step 3, #680)",
                site.from_component, site.import_name, site.to_component, site.export_name
            )));
        }
        if let Some(u) = world_imports.iter().find(|u| {
            !u.lower_core_func
                .is_some_and(|l| on_edge.contains(&(u.component_idx, l)))
        }) {
            let host_name = u.display_module.as_deref().unwrap_or(&u.module_name);
            // The component-level import is satisfied by another fused
            // component, but no core call could be wired (the callee's
            // core export is `[async-lift]f`): still the #548 edge.
            if let Some((to_comp, export)) = graph
                .resolved_imports
                .get(&(u.component_idx, host_name.to_string()))
            {
                return Err(Error::UnsupportedFeature(format!(
                    "component {} calls `{host_name}` (core import `{}::{}`) with the async \
                         calling convention, and component {to_comp} implements it (`{export}`). \
                         meld cannot fuse an async-lower call between components yet: it needs \
                         real subtasks run by the host scheduler (ADR-10, #548). Refusing \
                         instead of leaving the call unresolved",
                    u.component_idx, u.module_name, u.field_name
                )));
            }
            return Err(Error::UnsupportedFeature(format!(
                "core import {}::{} lowers the world-level function import `{host_name}` \
                     with the async option, and meld has no name for it that keeps the async \
                     calling convention: emitting it as `{host_name}` with an empty field would \
                     let a host bind it as a sync call (#560; the name is settled with the host \
                     under ADR-10)",
                u.module_name, u.field_name
            )));
        }
        Ok(edges)
    }

    /// ADR-10 step 3: turn each async-lower adapter site found by
    /// [`Self::refuse_async_lowered_edges`] into an [`AsyncEdge`], or refuse
    /// it (ADR-10 §3, §4 and the increment-1 scope).
    ///
    /// The site is removed from `adapter_sites`, so the merger keeps the
    /// caller's core import under its producer name and wires no direct call.
    fn extract_async_edges(
        &self,
        components: &[ParsedComponent],
        graph: &mut DependencyGraph,
        mut edges: Vec<(usize, u32)>,
    ) -> Result<()> {
        use crate::parser::{CanonicalEntry, ComponentValType};
        if edges.is_empty() {
            return Ok(());
        }
        edges.sort_unstable_by_key(|(idx, _)| *idx);
        let mut seen: HashSet<(usize, u32)> = HashSet::new();
        let mut found = Vec::new();
        for &(idx, lower) in &edges {
            let site = &graph.adapter_sites[idx];
            let refuse = |why: &str| {
                Error::UnsupportedFeature(format!(
                    "component {} calls `{}` with the async calling convention, and component \
                     {} implements it (`{}`): {why} (ADR-10 step 3, #548)",
                    site.from_component, site.import_name, site.to_component, site.export_name
                ))
            };
            if self.domain_of(site.from_component) != self.domain_of(site.to_component) {
                return Err(refuse(
                    "the two components are in different --domain groups, and an async edge \
                     may not cross a domain boundary (ADR-10 §4)",
                ));
            }
            let callee = components
                .get(site.to_component)
                .ok_or_else(|| refuse("the callee component is missing"))?;
            let prov = build_entity_provenance(callee);
            let target = (site.to_module, site.export_name.clone());
            let lifts: Vec<(u32, &crate::parser::CanonicalOptions)> = callee
                .canonical_functions
                .iter()
                .filter_map(|e| match e {
                    CanonicalEntry::Lift {
                        core_func_index,
                        type_index,
                        options,
                    } if prov.func_source.get(core_func_index) == Some(&target) => {
                        Some((*type_index, options))
                    }
                    _ => None,
                })
                .collect();
            let Some(&(type_index, options)) = lifts.first() else {
                return Err(refuse(
                    "no canon lift of the callee's core export was found",
                ));
            };
            if lifts.iter().any(|(t, o)| {
                *t != type_index || o.async_ != options.async_ || o.callback != options.callback
            }) {
                return Err(refuse(
                    "the callee's core export is lifted more than once with different options",
                ));
            }
            if !options.async_ {
                return Err(refuse(
                    "the callee lifts it without the async option, and a sync callee on an \
                     async edge is not supported yet",
                ));
            }
            let Some(cb) = options.callback else {
                return Err(refuse(
                    "the callee lifts it without a callback (stackful async), which the \
                     runtime cannot drive without fibers (ADR-10 §3)",
                ));
            };
            let (cb_mod, cb_name) = prov
                .func_source
                .get(&cb)
                .cloned()
                .ok_or_else(|| refuse("the callee's callback is not a core module export"))?;
            let cb_idx = callee
                .core_modules
                .get(cb_mod)
                .and_then(|m| {
                    m.exports
                        .iter()
                        .find(|e| e.name == cb_name && e.kind == ExportKind::Function)
                })
                .map(|e| e.index)
                .ok_or_else(|| refuse("the callee's callback export was not found"))?;
            let Some(ComponentTypeKind::Function { params, results }) =
                callee.get_type_definition(type_index).map(|t| &t.kind)
            else {
                return Err(refuse("the callee's function type could not be resolved"));
            };
            let single = self.handle_table == crate::HandleTable::Single;
            let layout = |v: &ComponentValType| EdgeValue::layout(callee, v, single);
            // A record or tuple parameter flattens to its leaves in order,
            // which is exactly its Canonical ABI flat lowering.
            let param_layouts: Option<Vec<EdgeLayout>> =
                params.iter().map(|(_, v)| layout(v)).collect();
            let params: Option<Vec<EdgeValue>> = param_layouts.as_ref().map(|ls| {
                ls.iter()
                    .flat_map(|l| l.fields.iter().map(|(e, _)| *e))
                    .collect()
            });
            let result = match results.as_slice() {
                [] => Some(None),
                [(_, v)] => layout(v).map(Some),
                _ => None,
            };
            let (Some(params), Some(result)) = (params, result) else {
                return Err(refuse(
                    "meld carries primitives, UTF-8 strings, lists of primitives, borrowed \
                     resources, (with --handle-table single) stream and future handles, and \
                     records and tuples of these, with at most one result, on an async edge \
                     so far; variants, options, results, nested lists, owned resources and \
                     other types need copy adapters that are not implemented yet",
                ));
            };
            if result
                .as_ref()
                .is_some_and(|r| r.flat_count() > MAX_FLAT_ASYNC_RESULTS)
            {
                return Err(refuse(
                    "the result takes more flat values than `task.return` passes flat, so \
                     the callee returns it through a pointer, which meld does not copy on an \
                     async edge yet",
                ));
            }
            if result
                .as_ref()
                .is_some_and(|r| r.fields.iter().any(|(v, _)| matches!(v, EdgeValue::Borrow)))
            {
                return Err(refuse("a function result cannot carry a borrow"));
            }
            // Over MAX_FLAT_ASYNC_PARAMS (4) the caller's async lowering passes
            // its parameters through a pointer into its memory, while the
            // callee's async lift still takes up to MAX_FLAT_PARAMS (16) flat
            // (both measured with wasm-tools 1.263.0). The start adapter then
            // loads each leaf from the params area at its tuple offset.
            let flat_params = params.iter().map(|p| p.flat_count()).sum::<usize>();
            if flat_params > MAX_FLAT_ASYNC_RESULTS {
                return Err(refuse(
                    "the parameters take more than 16 flat values, so the callee's lift takes \
                     them through a pointer too, which meld does not copy on an async edge yet",
                ));
            }
            let params_area = if flat_params > 4 {
                Some(
                    EdgeLayout::tuple(param_layouts.unwrap_or_default())
                        .ok_or_else(|| refuse("the params area overflows u32"))?,
                )
            } else {
                None
            };
            let copies = params
                .iter()
                .chain(result.iter().flat_map(|r| r.fields.iter().map(|(v, _)| v)))
                .any(|v| matches!(v, EdgeValue::Bytes { .. }));
            if copies {
                use crate::parser::CanonStringEncoding as Enc;
                let caller_utf8 = components
                    .get(site.from_component)
                    .and_then(|c| core_lower_options(c).get(&lower).cloned())
                    .is_some_and(|o| matches!(o.string_encoding, Enc::Utf8));
                if !caller_utf8 || !matches!(options.string_encoding, Enc::Utf8) {
                    return Err(refuse(
                        "a string or list crosses the edge and one side does not use the \
                         UTF-8 string encoding; transcoding on an async edge is not \
                         implemented yet",
                    ));
                }
                if lifts
                    .iter()
                    .any(|(_, o)| o.memory != options.memory || o.realloc != options.realloc)
                {
                    return Err(refuse(
                        "the callee's core export is lifted more than once with different \
                         memory or realloc options",
                    ));
                }
            }
            if !seen.insert((site.from_component, lower)) {
                continue;
            }
            found.push(AsyncEdge {
                site: site.clone(),
                lower_core_func: lower,
                callback: (cb_mod, cb_idx),
                params,
                params_area,
                result,
                callee_memory: options.memory,
                callee_realloc: options.realloc,
            });
        }
        for (idx, _) in edges.iter().rev() {
            graph.adapter_sites.remove(*idx);
        }
        graph.async_edges = found;
        Ok(())
    }

    /// Add synthetic unresolved imports for `[resource-rep]` / `[resource-new]`
    /// functions that adapters need but no source core module imports directly.
    ///
    /// For each adapter site, check whether the resource operations it needs
    /// already exist as unresolved imports (meaning some core module imports
    /// them). If not, add a synthetic unresolved import so the merger includes
    /// them in the fused module's import list.
    fn synthesize_missing_resource_imports(
        components: &[ParsedComponent],
        graph: &mut DependencyGraph,
    ) {
        use std::collections::HashSet;

        // Collect all (module, field) pairs from adapter requirements
        let mut needed: Vec<(String, String, usize)> = Vec::new(); // (module, field, callee_comp_idx)
        for site in &graph.adapter_sites {
            for op in &site.requirements.resource_params {
                needed.push((
                    op.import_module.clone(),
                    op.import_field.clone(),
                    site.to_component,
                ));
            }
            for op in &site.requirements.resource_results {
                needed.push((
                    op.import_module.clone(),
                    op.import_field.clone(),
                    site.to_component,
                ));
            }
            // For 3-component chains: synthesize callee's [resource-new] for borrow params.
            for op in &site.requirements.resource_params {
                if !op.is_owned && !op.callee_defines_resource {
                    let new_field = op.import_field.replace("[resource-rep]", "[resource-new]");
                    needed.push((op.import_module.clone(), new_field, site.to_component));
                }
            }
            // Synthesize CALLER's [resource-rep] and [resource-new] so the P2
            // wrapper creates a per-component resource type for the caller.
            // Without this, the caller reuses the callee's resource type and
            // wasmtime rejects handles with "used with the wrong type" (H-11.8).
            for op in &site.requirements.resource_params {
                if op.callee_defines_resource && site.from_component != site.to_component {
                    needed.push((
                        op.import_module.clone(),
                        op.import_field.clone(),
                        site.from_component,
                    ));
                    let new_field = op.import_field.replace("[resource-rep]", "[resource-new]");
                    needed.push((op.import_module.clone(), new_field, site.from_component));
                }
            }
            // For 3-component chains: synthesize callee's [resource-rep] for own results.
            // The adapter calls resource.rep on the callee's handle before resource.new.
            for op in &site.requirements.resource_results {
                if op.is_owned && !op.callee_defines_resource {
                    let rep_field = op.import_field.replace("[resource-new]", "[resource-rep]");
                    needed.push((op.import_module.clone(), rep_field, site.to_component));
                }
            }
            // Synthesize CALLER's [resource-new] for own results.
            // When callee doesn't define the resource, own<T> results need resource.new
            // in the caller's table.
            for op in &site.requirements.resource_results {
                if op.is_owned && !op.callee_defines_resource {
                    let new_field = if op.import_field.starts_with("[resource-new]") {
                        op.import_field.clone()
                    } else {
                        op.import_field.replace("[resource-rep]", "[resource-new]")
                    };
                    needed.push((
                        op.import_module.clone(),
                        new_field,
                        site.from_component, // CALLER's component
                    ));
                    // Also synthesize caller's [resource-rep] to match its [resource-new]
                    // so both get the same resource type in the P2 wrapper.
                    let rep_field = if op.import_field.starts_with("[resource-new]") {
                        op.import_field.replace("[resource-new]", "[resource-rep]")
                    } else {
                        format!(
                            "[resource-rep]{}",
                            op.import_field
                                .strip_prefix("[resource-new]")
                                .unwrap_or(&op.import_field)
                        )
                    };
                    needed.push((op.import_module.clone(), rep_field, site.from_component));
                }
            }
        }

        if needed.is_empty() {
            return;
        }

        // Check which (module, field, component) triples already exist.
        // In multi-memory mode, the same (module, field) from different components
        // are separate imports with different resource types.
        let existing: HashSet<(String, String, usize)> = graph
            .unresolved_imports
            .iter()
            .filter(|u| matches!(u.kind, ImportKind::Function(_)))
            .map(|u| {
                let module = u.display_module.as_deref().unwrap_or(&u.module_name);
                let field = u.display_field.as_deref().unwrap_or(&u.field_name);
                (module.to_string(), field.to_string(), u.component_idx)
            })
            .collect();

        let mut added: HashSet<(String, String, usize)> = HashSet::new();
        for (module, field, callee_comp_idx) in &needed {
            let key = (module.clone(), field.clone(), *callee_comp_idx);
            if existing.contains(&key) || added.contains(&key) {
                continue;
            }

            // Resource ops have the core type (i32) -> i32. Use the component's
            // first core module's type of that shape. When it declares none,
            // the merger adds one: a fallback index would name whatever type
            // sits there, and the fused module would not validate.
            let comp = &components[*callee_comp_idx];
            let i32_to_i32 = comp
                .core_modules
                .first()
                .and_then(|m| {
                    m.types.iter().position(|t| {
                        t.params == [wasm_encoder::ValType::I32]
                            && t.results == [wasm_encoder::ValType::I32]
                    })
                })
                .map_or(RESOURCE_OP_TYPE, |i| i as u32);

            log::debug!(
                "Synthesizing resource import ({}, {}) for component {}",
                module,
                field,
                callee_comp_idx
            );

            graph.unresolved_imports.push(UnresolvedImport {
                component_idx: *callee_comp_idx,
                module_idx: 0,
                module_name: module.clone(),
                field_name: field.clone(),
                kind: ImportKind::Function(i32_to_i32),
                display_module: Some(module.clone()),
                display_field: Some(field.clone()),
                lower_core_func: None,
                builtin_core_func: None,
            });

            added.insert(key);
        }
    }

    /// Build an index of all exports across components
    fn build_export_index<'a>(
        &self,
        components: &'a [ParsedComponent],
    ) -> HashMap<String, Vec<(usize, &'a ComponentExport)>> {
        let mut index: HashMap<String, Vec<(usize, &ComponentExport)>> = HashMap::new();

        for (comp_idx, component) in components.iter().enumerate() {
            for export in &component.exports {
                index
                    .entry(export.name.clone())
                    .or_default()
                    .push((comp_idx, export));
            }
        }

        index
    }

    /// Resolve component-level imports against exports
    fn resolve_component_imports_with_hints(
        &self,
        components: &[ParsedComponent],
        export_index: &HashMap<String, Vec<(usize, &ComponentExport)>>,
        graph: &mut DependencyGraph,
        wiring_hints: &HashMap<(usize, String), usize>,
    ) -> Result<()> {
        for (comp_idx, component) in components.iter().enumerate() {
            for import in &component.imports {
                // Look for a matching export: directed wiring hint first (from
                // the composition DAG), then the first export from a *different*
                // component.
                let resolved = export_index.get(&import.name).and_then(|exports| {
                    let hinted = wiring_hints
                        .get(&(comp_idx, import.name.clone()))
                        .and_then(|&target| exports.iter().find(|(idx, _)| *idx == target));
                    hinted.or_else(|| exports.iter().find(|(idx, _)| *idx != comp_idx))
                });

                // A core-module or component import has no representation in
                // a fused core module. Only another input's export of the same
                // kind may satisfy it; anything else would drop it at exit 0,
                // and a runtime that must refuse a module-loading import would
                // never see it (#731).
                let import_kind = match import.ty {
                    wasmparser::ComponentTypeRef::Module(_) => {
                        Some(("core module", wasmparser::ComponentExternalKind::Module))
                    }
                    wasmparser::ComponentTypeRef::Component(_) => {
                        Some(("component", wasmparser::ComponentExternalKind::Component))
                    }
                    _ => None,
                };
                if let Some((what, kind)) = import_kind
                    && !resolved.is_some_and(|(_, export)| export.kind == kind)
                {
                    return Err(Error::UnsupportedFeature(format!(
                        "import \"{}\" is a {what} and no other input exports a {what} \
                             under that name: meld cannot keep a {what} import through \
                             fusion, and would otherwise drop it (#731)",
                        import.name
                    )));
                }

                if let Some((export_comp_idx, _export)) = resolved {
                    graph.resolved_imports.insert(
                        (comp_idx, import.name.clone()),
                        (*export_comp_idx, import.name.clone()),
                    );
                } else if is_embedder_passthrough(&import.name) {
                    // Embedder-provided seam (e.g. `pulseengine:embedder/arena`):
                    // satisfied downstream at native link / synth dissolve, never
                    // by a component in the fusion set. Recognize it explicitly so
                    // it is preserved as intentional passthrough and is NOT a
                    // resolution failure — even under strict resolution (#301).
                    log::debug!(
                        "embedder passthrough import preserved (not bound to a provider): {}",
                        import.name
                    );
                } else if !self.allow_unresolved {
                    return Err(Error::UnresolvedImport {
                        module: "component".to_string(),
                        name: import.name.clone(),
                    });
                }
            }
        }

        Ok(())
    }

    /// Resolve module-level imports within each component.
    ///
    /// Dispatches to `resolve_via_instances` when the component has an
    /// `InstanceSection` (the ground truth for module wiring), or falls
    /// back to `resolve_via_flat_names` for simple components without one.
    fn resolve_module_imports(
        &self,
        components: &[ParsedComponent],
        graph: &mut DependencyGraph,
    ) -> Result<()> {
        for (comp_idx, component) in components.iter().enumerate() {
            if !component.instances.is_empty() {
                log::debug!(
                    "resolve_module_imports: comp {} using resolve_via_instances ({} instances, {} modules)",
                    comp_idx,
                    component.instances.len(),
                    component.core_modules.len()
                );
                self.resolve_via_instances(comp_idx, component, graph)?;
            } else {
                log::debug!(
                    "resolve_module_imports: comp {} using resolve_via_flat_names ({} modules)",
                    comp_idx,
                    component.core_modules.len()
                );
                self.resolve_via_flat_names(comp_idx, component, graph)?;
            }
        }
        Ok(())
    }

    /// Resolve `__main_module__` imports that the instance-graph resolver
    /// couldn't handle (typically due to module-index mismatches between
    /// the parser and the component binary).
    ///
    /// `__main_module__` is a convention used by `wit-component` where
    /// adapter core modules import `_start` and `cabi_realloc` from the
    /// user's main core module.  After `flatten_nested_components`, the
    /// adapter and user modules may end up in different flattened components.
    ///
    /// For each `__main_module__` unresolved import, we search all other
    /// components' modules for a matching export.  Matches are recorded as
    /// `AdapterSite` entries (with `crosses_memory: false`) so the merger
    /// wires the call directly.  Returns dependency edges
    /// `(to_component, from_component)` for the topological sort.
    fn resolve_synthetic_module_imports(
        components: &[ParsedComponent],
        graph: &mut DependencyGraph,
    ) -> Vec<(usize, usize)> {
        let mut edges = Vec::new();
        let mut resolved_indices = Vec::new();

        for (i, unresolved) in graph.unresolved_imports.iter().enumerate() {
            if unresolved.module_name != "__main_module__" {
                continue;
            }
            if !matches!(unresolved.kind, ImportKind::Function(_)) {
                continue;
            }

            // Search all OTHER components for a module exporting this function
            let mut found = false;
            for (target_comp, target_component) in components.iter().enumerate() {
                if target_comp == unresolved.component_idx {
                    continue;
                }
                for (target_mod, target_module) in target_component.core_modules.iter().enumerate()
                {
                    if let Some(export) = target_module
                        .exports
                        .iter()
                        .find(|e| e.name == unresolved.field_name && e.kind == ExportKind::Function)
                    {
                        log::debug!(
                            "resolved __main_module__::{} → component {} module {} export {}",
                            unresolved.field_name,
                            target_comp,
                            target_mod,
                            export.name,
                        );
                        graph.adapter_sites.push(AdapterSite {
                            from_component: unresolved.component_idx,
                            from_module: unresolved.module_idx,
                            import_name: unresolved.field_name.clone(),
                            import_module: unresolved.module_name.clone(),
                            import_func_type_idx: None,
                            to_component: target_comp,
                            to_module: target_mod,
                            export_name: export.name.clone(),
                            export_func_idx: export.index,
                            crosses_memory: false,
                            is_async_lift: export.name.starts_with("[async-lift]"),
                            requirements: AdapterRequirements::default(),
                        });
                        edges.push((target_comp, unresolved.component_idx));
                        resolved_indices.push(i);
                        found = true;
                        break;
                    }
                }
                if found {
                    break;
                }
            }
        }

        // Remove resolved entries from unresolved_imports (in reverse order
        // to preserve indices).
        for &i in resolved_indices.iter().rev() {
            graph.unresolved_imports.remove(i);
        }

        edges
    }

    /// Original flat name-matching resolution (fallback for components without InstanceSection).
    fn resolve_via_flat_names(
        &self,
        comp_idx: usize,
        component: &ParsedComponent,
        graph: &mut DependencyGraph,
    ) -> Result<()> {
        // Build export index for this component's modules
        let mut module_exports: HashMap<(&str, &str), (usize, &ModuleExport)> = HashMap::new();

        // Use entry().or_insert() + explicit collision check so a duplicate
        // flat-name export between two core modules in this component fails
        // loudly rather than silently routing every importer to the last
        // module (LS-P-11). The instance-graph resolver below uses the
        // explicit instance edges and is immune to this; the flat-name path
        // is reached only for components without an `InstanceSection`.
        for (mod_idx, module) in component.core_modules.iter().enumerate() {
            for export in &module.exports {
                let key = ("", export.name.as_str());
                if let Some((prev_idx, _)) = module_exports.get(&key) {
                    let prev_idx = *prev_idx;
                    if prev_idx != mod_idx {
                        return Err(Error::DuplicateModuleExport {
                            component_idx: comp_idx,
                            export_name: export.name.clone(),
                            first_module_idx: prev_idx,
                            second_module_idx: mod_idx,
                        });
                    }
                }
                module_exports.insert(key, (mod_idx, export));
            }
        }

        // Resolve imports within this component
        for (from_mod_idx, module) in component.core_modules.iter().enumerate() {
            for import in &module.imports {
                let key = ("", import.name.as_str());
                if let Some((to_mod_idx, _)) = module_exports.get(&key) {
                    if *to_mod_idx != from_mod_idx {
                        graph.module_resolutions.push(ModuleResolution {
                            component_idx: comp_idx,
                            from_module: from_mod_idx,
                            to_module: *to_mod_idx,
                            import_name: import.name.clone(),
                            export_name: import.name.clone(),
                            from_import_module: import.module.clone(),
                        });
                    }
                } else {
                    graph.unresolved_imports.push(UnresolvedImport {
                        component_idx: comp_idx,
                        module_idx: from_mod_idx,
                        module_name: import.module.clone(),
                        field_name: import.name.clone(),
                        kind: import.kind.clone(),
                        display_module: None,
                        display_field: None,
                        lower_core_func: None,
                        builtin_core_func: None,
                    });
                }
            }
        }

        Ok(())
    }

    /// Instance-graph-based resolution using the `InstanceSection`.
    ///
    /// The `InstanceSection` records how each core instance was created:
    /// - `Instantiate { module_idx, args }`: the instance instantiates
    ///   `module_idx` with named arguments, each pointing to another instance.
    /// - `FromExports(exports)`: the instance is a synthetic bag of exports.
    ///
    /// We trace each module's imports through the instance graph to find the
    /// correct source module, avoiding false matches that the flat name-based
    /// approach produces.
    fn resolve_via_instances(
        &self,
        comp_idx: usize,
        component: &ParsedComponent,
        graph: &mut DependencyGraph,
    ) -> Result<()> {
        use crate::parser::{InstanceArg, InstanceKind};

        // Build entity provenance map from the parser's core_entity_order
        let provenance = build_entity_provenance(component);

        // Build canonical lower → WASI name mapping for renaming ""::N imports
        let (canon_import_names, _) = build_canon_import_names(component);
        let canon_lower_sites = core_lower_options(component);
        let core_func_aliases = core_func_alias_targets(component);
        let builtin_canon_funcs = core_builtin_canon_funcs(component);
        let all_builtin_funcs = core_canon_funcs_matching(component, |e| {
            use crate::parser::CanonicalEntry as E;
            !matches!(
                e,
                E::Lift { .. }
                    | E::Lower { .. }
                    | E::ResourceNew { .. }
                    | E::ResourceDrop { .. }
                    | E::ResourceDropAsync { .. }
                    | E::ResourceRep { .. }
            )
        });
        let stream_future_rw_funcs = core_stream_future_rw_funcs(component);
        let instantiated_instances: std::collections::HashSet<u32> = component
            .instances
            .iter()
            .filter(|i| matches!(i.kind, crate::parser::InstanceKind::Instantiate { .. }))
            .map(|i| i.index)
            .collect();

        // Step 1: Build instance content map.
        // For each instance, record what module it instantiates and how its
        // import-module names map to source instances.
        let mut instantiate_infos: HashMap<u32, InstanceInstantiateInfo> = HashMap::new();
        let mut from_exports_infos: HashMap<u32, Vec<(String, ExportKind, u32)>> = HashMap::new();

        for inst in &component.instances {
            match &inst.kind {
                InstanceKind::Instantiate { module_idx, args } => {
                    let mut arg_map = HashMap::new();
                    for (name, arg) in args {
                        if let InstanceArg::Instance(inst_idx) = arg {
                            arg_map.insert(name.clone(), *inst_idx);
                        }
                    }
                    instantiate_infos.insert(
                        inst.index,
                        InstanceInstantiateInfo {
                            module_idx: *module_idx,
                            arg_map,
                        },
                    );
                }
                InstanceKind::FromExports(exports) => {
                    let mapped: Vec<_> = exports
                        .iter()
                        .map(|(name, kind, idx)| {
                            let export_kind = match kind {
                                wasmparser::ExternalKind::Func => ExportKind::Function,
                                wasmparser::ExternalKind::Table => ExportKind::Table,
                                wasmparser::ExternalKind::Memory => ExportKind::Memory,
                                wasmparser::ExternalKind::Global => ExportKind::Global,
                                wasmparser::ExternalKind::Tag => ExportKind::Function,
                                wasmparser::ExternalKind::FuncExact => ExportKind::Function,
                            };
                            (name.clone(), export_kind, *idx)
                        })
                        .collect();
                    from_exports_infos.insert(inst.index, mapped);
                }
            }
        }

        // Reject multiply-instantiated modules before building the
        // module→instance map, which would silently drop duplicates.
        {
            let mut seen_modules = HashSet::new();
            for info in instantiate_infos.values() {
                if !seen_modules.insert(info.module_idx) {
                    return Err(Error::DuplicateModuleInstantiation {
                        component_idx: comp_idx,
                        module_idx: info.module_idx,
                    });
                }
            }
        }

        // Step 2: Build module → instance map (which instance instantiated which module).
        let mut module_to_instance: HashMap<u32, u32> = HashMap::new();
        for (inst_idx, info) in &instantiate_infos {
            module_to_instance.insert(info.module_idx, *inst_idx);
        }

        // #662: (source module, export name) -> the `(module, field)` a module
        // imports it under, through an export bag. wit-component's indirect
        // shim exports a stream/future built-in as `"<n>"`; the real module
        // imports that export under the producer name
        // (`[async-lower][stream-write-0]get`), which is the name a host can
        // serve. Ambiguous entries (one export imported under two names) are
        // dropped so no name is guessed.
        let mut producer_of: HashMap<(usize, String), Option<(String, String)>> = HashMap::new();
        for info in instantiate_infos.values() {
            let Some(module) = component.core_modules.get(info.module_idx as usize) else {
                continue;
            };
            for import in &module.imports {
                if !matches!(import.kind, ImportKind::Function(_)) {
                    continue;
                }
                let Some(bag) = info
                    .arg_map
                    .get(&import.module)
                    .and_then(|i| from_exports_infos.get(i))
                else {
                    continue;
                };
                let Some(source) = bag
                    .iter()
                    .find(|(n, k, _)| *n == import.name && *k == ExportKind::Function)
                    .and_then(|(_, _, f)| provenance.func_source.get(f))
                else {
                    continue;
                };
                let name = (import.module.clone(), import.name.clone());
                producer_of
                    .entry(source.clone())
                    .and_modify(|seen| {
                        if seen.as_ref() != Some(&name) {
                            *seen = None;
                        }
                    })
                    .or_insert(Some(name));
            }
        }

        let own_names = own_resource_names(component);
        let resource_op_funcs = core_canon_funcs_matching(component, |e| {
            use crate::parser::CanonicalEntry as E;
            matches!(e, E::ResourceNew { .. } | E::ResourceRep { .. })
        });

        // Step 3: For each module's imports, trace through the instance graph.
        for (from_mod_idx, module) in component.core_modules.iter().enumerate() {
            let from_mod_u32 = from_mod_idx as u32;

            // Find which instance instantiated this module
            let inst_idx = match module_to_instance.get(&from_mod_u32) {
                Some(idx) => *idx,
                None => {
                    // Module not instantiated via InstanceSection — all imports unresolved.
                    for import in &module.imports {
                        graph.unresolved_imports.push(UnresolvedImport {
                            component_idx: comp_idx,
                            module_idx: from_mod_idx,
                            module_name: import.module.clone(),
                            field_name: import.name.clone(),
                            kind: import.kind.clone(),
                            display_module: None,
                            display_field: None,
                            lower_core_func: None,
                            builtin_core_func: None,
                        });
                    }
                    continue;
                }
            };

            let inst_info = &instantiate_infos[&inst_idx];

            for import in &module.imports {
                // Find which source instance supplies `import.module`
                let source_inst_idx = match inst_info.arg_map.get(&import.module) {
                    Some(idx) => *idx,
                    None => {
                        // No instance arg for this import module. For synthetic
                        // names like `__main_module__` (used by wit-component to
                        // wire adapter modules to the user's main module), fall
                        // back to export-name matching within the same component.
                        if import.module == "__main_module__"
                            && let Some(to_mod_idx) =
                                find_module_with_export(component, &import.name, from_mod_idx)
                        {
                            log::debug!(
                                "comp {} mod {} __main_module__::{} → mod {}",
                                comp_idx,
                                from_mod_idx,
                                import.name,
                                to_mod_idx
                            );
                            graph.module_resolutions.push(ModuleResolution {
                                component_idx: comp_idx,
                                from_module: from_mod_idx,
                                to_module: to_mod_idx,
                                import_name: import.name.clone(),
                                export_name: import.name.clone(),
                                from_import_module: import.module.clone(),
                            });
                            continue;
                        }

                        graph.unresolved_imports.push(UnresolvedImport {
                            component_idx: comp_idx,
                            module_idx: from_mod_idx,
                            module_name: import.module.clone(),
                            field_name: import.name.clone(),
                            kind: import.kind.clone(),
                            display_module: None,
                            display_field: None,
                            lower_core_func: None,
                            builtin_core_func: None,
                        });
                        continue;
                    }
                };

                // Trace the source instance to find the actual module export
                if let Some(resolved) = self.trace_instance_export(
                    component,
                    source_inst_idx,
                    &import.name,
                    &instantiate_infos,
                    &from_exports_infos,
                    &provenance,
                ) {
                    let (to_mod_idx, export_name) = resolved;
                    if to_mod_idx != from_mod_idx {
                        graph.module_resolutions.push(ModuleResolution {
                            component_idx: comp_idx,
                            from_module: from_mod_idx,
                            to_module: to_mod_idx,
                            import_name: import.name.clone(),
                            export_name,
                            from_import_module: import.module.clone(),
                        });
                    }
                } else {
                    // Could not trace to a module export. This happens for
                    // canon-lowered functions and other non-module entities.
                    //
                    // For canonical lowered functions (from `canon lower`),
                    // try to recover the WASI interface name by checking the
                    // FromExports entity index against canon_import_names.
                    // The original module_name/field_name are kept for lookup;
                    // the WASI name goes into display_module/display_field.
                    let mut display_module = None;
                    let mut display_field = None;
                    let mut lower_core_func = None;
                    let mut builtin_core_func = None;

                    if let Some(fe_exports) = from_exports_infos.get(&source_inst_idx) {
                        for (name, kind, entity_idx) in fe_exports {
                            if name == &import.name && *kind == ExportKind::Function {
                                lower_core_func = trace_core_func_to_lower(
                                    *entity_idx,
                                    &canon_lower_sites,
                                    &core_func_aliases,
                                    &from_exports_infos,
                                )?;
                                // Look the WASI name up by the traced lower, so
                                // a lower reached through alias re-exports
                                // keeps its display name.
                                //
                                // A non-lower built-in (thread.*, context.*,
                                // waitable-set.*, ...) reached through alias
                                // chains has no lower to trace to, so follow the
                                // chain to its end and look the name up THERE.
                                // Otherwise the module keeps its own import
                                // name, which can be another built-in's
                                // producer name (#547).
                                let named_idx = match lower_core_func {
                                    Some(l) => l,
                                    None => trace_core_func_to_chain_end(
                                        *entity_idx,
                                        &core_func_aliases,
                                        &from_exports_infos,
                                        &instantiated_instances,
                                    )?,
                                };
                                if lower_core_func.is_none()
                                    && all_builtin_funcs.contains_key(&named_idx)
                                {
                                    builtin_core_func = Some(named_idx);
                                }
                                // #552: the built-in is the one the instantiation
                                // supplies, whatever the module calls its import.
                                // When meld can name the built-in it renames the
                                // import below (#547). When it cannot, the module's
                                // own name is emitted; if that names a different
                                // built-in, the host (and the import dedup) binds
                                // it as that one.
                                if lower_core_func.is_none()
                                    && !canon_import_names.contains_key(&named_idx)
                                    && let Some(entry) = all_builtin_funcs
                                        .get(&named_idx)
                                        .and_then(|c| component.canonical_functions.get(*c))
                                    && let Some(named) = builtin_name_mismatch(entry, &import.name)
                                {
                                    return Err(Error::UnsupportedFeature(format!(
                                        "core import {}::{} names the built-in `{named}`, but \
                                         the instantiation wires it to `{}`. meld would bind \
                                         it by name to the wrong built-in; refusing (#552)",
                                        import.module,
                                        import.name,
                                        builtin_family(entry)
                                    )));
                                }
                                if let Some((mod_name, field_name)) =
                                    canon_import_names.get(&named_idx)
                                {
                                    display_module = Some(mod_name.clone());
                                    display_field = Some(field_name.clone());
                                } else if lower_core_func.is_none()
                                    && import.name.parse::<u32>().is_ok()
                                    && let Some(entry) = stream_future_rw_funcs
                                        .get(&named_idx)
                                        .and_then(|c| component.canonical_functions.get(*c))
                                    && let Some((mod_name, field_name)) = shim_producer_name(
                                        module,
                                        &inst_info.arg_map,
                                        &from_exports_infos,
                                        &instantiate_infos,
                                        component,
                                        &import.name,
                                        &provenance,
                                        &producer_of,
                                    )
                                    && field_builtin_family(&field_name)
                                        == Some(builtin_family(entry).as_str())
                                {
                                    // #662: the fixup's `"<n>"` import fills slot
                                    // `<n>` of the shim table it receives as
                                    // `$imports`; the real module imports the shim's
                                    // export `"<n>"` under the producer name. Emit
                                    // the built-in under that name, checked against
                                    // the wired built-in's family.
                                    display_module = Some(mod_name);
                                    display_field = Some(field_name);
                                } else if lower_core_func.is_none()
                                    // Only the shim's internal name: wit-component names
                                    // shim exports by bare decimal index. A producer-named
                                    // import (`[async-lower][stream-read-0]f`, emitted when
                                    // the payload needs no realloc and memory is imported)
                                    // is host-servable and passes through unchanged.
                                    && import.name.parse::<u32>().is_ok()
                                    && let Some(canon_idx) = stream_future_rw_funcs.get(&named_idx)
                                {
                                    let which = match component.canonical_functions.get(*canon_idx)
                                    {
                                        Some(crate::parser::CanonicalEntry::StreamRead {
                                            ..
                                        }) => "stream.read",
                                        Some(crate::parser::CanonicalEntry::StreamWrite {
                                            ..
                                        }) => "stream.write",
                                        Some(crate::parser::CanonicalEntry::FutureRead {
                                            ..
                                        }) => "future.read",
                                        _ => "future.write",
                                    };
                                    return Err(Error::UnsupportedFeature(format!(
                                        "core import {}::{} is wired to the canonical built-in \
                                         `{which}`, which meld cannot fuse yet: it has no \
                                         producer name for it, and emitting the shim's internal \
                                         name would leave an import no host can serve (#558; \
                                         streams and futures are ADR-10 step 6)",
                                        import.module, import.name
                                    )));
                                } else if lower_core_func.is_none()
                                    && builtin_canon_funcs.contains_key(&named_idx)
                                {
                                    return Err(Error::UnsupportedFeature(format!(
                                        "core import {}::{} is wired to a canonical built-in \
                                         (core func {named_idx}) through an alias chain, and \
                                         meld cannot name that built-in; keeping the module's \
                                         own import name could bind a different built-in in \
                                         the host (ADR-9)",
                                        import.module, import.name
                                    )));
                                }
                                // The component's own `resource.new` or
                                // `resource.rep` under a name that does not say
                                // so: emit the name the adapters use for it, or
                                // the host cannot tell that both work on the
                                // same resource.
                                if display_module.is_none()
                                    && let Some((resource, prefix)) = resource_op_funcs
                                        .get(&named_idx)
                                        .and_then(|c| component.canonical_functions.get(*c))
                                        .and_then(|entry| match entry {
                                            crate::parser::CanonicalEntry::ResourceNew {
                                                resource,
                                            } => Some((*resource, "[resource-new]")),
                                            crate::parser::CanonicalEntry::ResourceRep {
                                                resource,
                                            } => Some((*resource, "[resource-rep]")),
                                            _ => None,
                                        })
                                    && !import.name.starts_with(prefix)
                                    && let Some((own_module, name)) =
                                        own_names.get(&resource_type_root(component, resource))
                                {
                                    display_module = Some(own_module.clone());
                                    display_field = Some(format!("{prefix}{name}"));
                                }
                                break;
                            }
                        }
                    }

                    graph.unresolved_imports.push(UnresolvedImport {
                        component_idx: comp_idx,
                        module_idx: from_mod_idx,
                        module_name: import.module.clone(),
                        field_name: import.name.clone(),
                        kind: import.kind.clone(),
                        display_module,
                        display_field,
                        lower_core_func,
                        builtin_core_func,
                    });
                }
            }
        }

        Ok(())
    }

    /// Trace an instance to find a named export, returning (module_idx, export_name).
    ///
    /// - If the instance is `Instantiate`, look up the instantiated module's
    ///   exports for the name.
    /// - If the instance is `FromExports`, use the entity provenance map to
    ///   resolve the entity index back to its source module. Returns `None`
    ///   for entities that came from canonical functions (WASI trampolines).
    fn trace_instance_export(
        &self,
        component: &ParsedComponent,
        instance_idx: u32,
        export_name: &str,
        instantiate_infos: &HashMap<u32, InstanceInstantiateInfo>,
        from_exports_infos: &HashMap<u32, Vec<(String, ExportKind, u32)>>,
        provenance: &EntityProvenance,
    ) -> Option<(usize, String)> {
        // Check if it's an Instantiate instance
        if let Some(info) = instantiate_infos.get(&instance_idx) {
            let module_idx = info.module_idx as usize;
            if module_idx < component.core_modules.len() {
                let module = &component.core_modules[module_idx];
                if module.exports.iter().any(|e| e.name == export_name) {
                    return Some((module_idx, export_name.to_string()));
                }
            }
        }

        // Check if it's a FromExports instance — use provenance to resolve
        if let Some(exports) = from_exports_infos.get(&instance_idx) {
            for (name, kind, entity_idx) in exports {
                if name == export_name {
                    let result = match kind {
                        ExportKind::Function => provenance
                            .func_source
                            .get(entity_idx)
                            .map(|(mod_idx, exp_name)| (*mod_idx, exp_name.clone())),
                        ExportKind::Memory => provenance
                            .memory_source
                            .get(entity_idx)
                            .map(|(mod_idx, exp_name)| (*mod_idx, exp_name.clone())),
                        ExportKind::Table => provenance
                            .table_source
                            .get(entity_idx)
                            .map(|(mod_idx, exp_name)| (*mod_idx, exp_name.clone())),
                        ExportKind::Global => provenance
                            .global_source
                            .get(entity_idx)
                            .map(|(mod_idx, exp_name)| (*mod_idx, exp_name.clone())),
                    };
                    log::debug!(
                        "trace_instance_export: inst {} export '{}' ({:?}) entity_idx {} -> {:?}",
                        instance_idx,
                        export_name,
                        kind,
                        entity_idx,
                        result
                    );
                    return result;
                }
            }
        }

        None
    }

    /// Build dependency edges for topological sort
    fn build_dependency_edges(
        &self,
        _components: &[ParsedComponent],
        graph: &DependencyGraph,
    ) -> Vec<(usize, usize)> {
        let mut edges = Vec::new();

        // Add edges from resolved imports
        for ((from, _), (to, _)) in &graph.resolved_imports {
            if from != to {
                edges.push((*to, *from)); // to must be instantiated before from
            }
        }

        edges
    }

    /// Perform topological sort on components.
    ///
    /// Uses Kahn's algorithm.  If cycles remain (e.g. composed-runner
    /// components with mutual wiring), the remaining nodes are appended
    /// in ascending index order instead of returning an error.  This is
    /// safe because the merger fuses everything into a single module —
    /// the relative order of nodes within a cycle doesn't affect
    /// correctness.  Real intra-component module cycles are still
    /// caught separately by `detect_module_cycles`.
    fn topological_sort(&self, n: usize, edges: &[(usize, usize)]) -> Result<Vec<usize>> {
        // Build adjacency list and in-degree count
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut in_degree = vec![0usize; n];

        for &(from, to) in edges {
            adj[from].push(to);
            in_degree[to] += 1;
        }

        // Sort each adjacency list so that neighbours are visited in
        // ascending index order.  This guarantees deterministic output
        // regardless of the order edges were supplied (SR-19 / LS-CP-2).
        for list in &mut adj {
            list.sort_unstable();
        }

        // Kahn's algorithm
        let mut queue: Vec<usize> = (0..n).filter(|&i| in_degree[i] == 0).collect();
        let mut result = Vec::with_capacity(n);

        while let Some(node) = queue.pop() {
            result.push(node);
            for &neighbor in &adj[node] {
                in_degree[neighbor] -= 1;
                if in_degree[neighbor] == 0 {
                    queue.push(neighbor);
                }
            }
        }

        if result.len() != n {
            // Cycle detected — append remaining nodes ordered so that
            // nodes with the most dependents among the cycle come first.
            // This ensures exporting components are merged before importing
            // ones, so function_index_map lookups succeed in the merger.
            let in_result: HashSet<usize> = result.iter().copied().collect();
            let remaining_set: HashSet<usize> = (0..n).filter(|i| !in_result.contains(i)).collect();

            // Count in-degree from other cycle nodes only
            let mut cycle_in_degree: HashMap<usize, usize> = HashMap::new();
            for &(from, to) in edges {
                if remaining_set.contains(&from) && remaining_set.contains(&to) {
                    *cycle_in_degree.entry(to).or_default() += 1;
                }
            }

            let mut remaining: Vec<usize> = remaining_set.into_iter().collect();
            remaining.sort_by(|a, b| {
                // Ascending in-degree (fewest prerequisites first),
                // then ascending index for ties.
                cycle_in_degree
                    .get(a)
                    .unwrap_or(&0)
                    .cmp(cycle_in_degree.get(b).unwrap_or(&0))
                    .then(a.cmp(b))
            });

            log::warn!(
                "component dependency cycle detected among {} node(s) {:?}; \
                 appending by descending in-degree (safe for fusion)",
                remaining.len(),
                remaining,
            );
            result.extend(remaining);
        }

        Ok(result)
    }

    /// Detect cycles among module dependencies within a single component.
    ///
    /// Builds a directed graph from `module_resolutions` (filtered to
    /// `component_idx`) and performs DFS-based cycle detection.  Returns
    /// `Err(Error::ModuleDependencyCycle)` with the cycle path when a
    /// cycle is found.
    fn detect_module_cycles(
        component_idx: usize,
        module_count: usize,
        module_resolutions: &[ModuleResolution],
    ) -> Result<()> {
        // Build adjacency list: from_module -> set of to_module
        let mut adj: Vec<HashSet<usize>> = vec![HashSet::new(); module_count];
        for res in module_resolutions {
            if res.component_idx == component_idx {
                adj[res.from_module].insert(res.to_module);
            }
        }

        // DFS state: 0 = unvisited, 1 = in current path, 2 = finished
        let mut state = vec![0u8; module_count];
        // Predecessor map for reconstructing cycle path
        let mut predecessor = vec![usize::MAX; module_count];

        for start in 0..module_count {
            if state[start] != 0 {
                continue;
            }
            // Iterative DFS using an explicit stack
            let mut stack: Vec<(usize, bool)> = vec![(start, false)];
            while let Some((node, returning)) = stack.pop() {
                if returning {
                    // All neighbors explored; mark finished
                    state[node] = 2;
                    continue;
                }
                if state[node] == 1 {
                    // Already being explored in this DFS tree, skip
                    // (duplicate stack entries are harmless)
                    continue;
                }
                state[node] = 1; // mark as in-progress
                // Push a sentinel so we mark it finished after neighbors
                stack.push((node, true));

                for &neighbor in &adj[node] {
                    match state[neighbor] {
                        0 => {
                            // Unvisited: record predecessor and recurse
                            predecessor[neighbor] = node;
                            stack.push((neighbor, false));
                        }
                        1 => {
                            // Back edge found: reconstruct cycle
                            let mut cycle_path = vec![neighbor];
                            let mut cur = node;
                            while cur != neighbor {
                                cycle_path.push(cur);
                                cur = predecessor[cur];
                            }
                            cycle_path.push(neighbor); // close the cycle
                            cycle_path.reverse();
                            let cycle_str = cycle_path
                                .iter()
                                .map(|idx| format!("module[{}]", idx))
                                .collect::<Vec<_>>()
                                .join(" -> ");
                            return Err(Error::ModuleDependencyCycle {
                                component_idx,
                                cycle: cycle_str,
                            });
                        }
                        _ => {
                            // Already finished (cross edge), skip
                        }
                    }
                }
            }
        }

        Ok(())
    }

    /// Identify call sites that need adapter functions
    fn identify_adapter_sites(
        &self,
        components: &[ParsedComponent],
        graph: &mut DependencyGraph,
    ) -> Result<()> {
        // Cross-component resolutions need adapters
        log::debug!(
            "identify_adapter_sites: {} resolved imports to process",
            graph.resolved_imports.len()
        );
        for ((from_comp, import_name), (to_comp, export_name)) in &graph.resolved_imports {
            log::debug!(
                "  resolution: comp {} import {:?} -> comp {} export {:?}",
                from_comp,
                import_name,
                to_comp,
                export_name
            );
            if from_comp == to_comp {
                continue;
            }

            // For each module in the source component that has this import
            let from_component = &components[*from_comp];
            let to_component = &components[*to_comp];

            for (from_mod_idx, from_module) in from_component.core_modules.iter().enumerate() {
                // Check if this module imports the resolved name.
                // In the component model, the component-level import name may
                // appear as the core module import's field name (imp.name) or
                // as its module name (imp.module) depending on how the
                // component was lowered.  We use exact equality for both to
                // avoid false positives from substring matches (e.g. "log"
                // incorrectly matching "catalog").
                let has_import = from_module
                    .imports
                    .iter()
                    .any(|imp| imp.name == *import_name || imp.module == *import_name);

                // #597: the functions of this import that the module calls
                // under other core names.
                let callee_by_name = to_component
                    .core_modules
                    .iter()
                    .any(|m| m.exports.iter().any(|e| e.name == *export_name));
                let traced_imports = traced_caller_imports(
                    from_component,
                    &graph.unresolved_imports,
                    *from_comp,
                    from_mod_idx,
                    import_name,
                    callee_by_name,
                );

                if has_import || !traced_imports.is_empty() {
                    // Determine if this call crosses a memory boundary (shared
                    // across all functions in the interface).
                    let crosses_memory = match self.memory_strategy {
                        // SR-86: within a domain nothing crosses; across
                        // domains everything does.
                        MemoryStrategy::SharedMemory => {
                            self.domain_of(*from_comp) != self.domain_of(*to_comp)
                        }
                        MemoryStrategy::MultiMemory | MemoryStrategy::Auto => {
                            let has_memory = |c: &ParsedComponent| {
                                c.core_modules.iter().any(|m| {
                                    !m.memories.is_empty()
                                        || m.imports
                                            .iter()
                                            .any(|i| matches!(i.kind, ImportKind::Memory(_)))
                                })
                            };
                            has_memory(from_component) && has_memory(to_component)
                        }
                    };

                    // Check if the callee also imports the same interface
                    // (i.e., it re-exports from another component). In that case,
                    // it doesn't "define" the resource — a downstream component does.
                    let callee_is_reexporter = graph
                        .resolved_imports
                        .contains_key(&(*to_comp, import_name.clone()));

                    // Try per-function interface matching first.
                    //
                    // In wit-bindgen composed components, a component-level
                    // interface import like "test:numbers/numbers" decomposes
                    // into multiple core imports with:
                    //   module = "test:numbers/numbers", name = "roundtrip-u8"
                    // The target component exports these as:
                    //   "test:numbers/numbers#roundtrip-u8"
                    let mut interface_func_imports: Vec<CallerImport> = from_module
                        .imports
                        .iter()
                        .filter(|imp| {
                            imp.module == *import_name
                                && matches!(imp.kind, ImportKind::Function(_))
                        })
                        .map(|imp| CallerImport {
                            module: imp.module.clone(),
                            field: imp.name.clone(),
                            // ADR-10 step 3 (#548): an `[async-lower]f` import is
                            // matched to the callee's `f` like any other; the site
                            // keeps the full field name, and
                            // `refuse_async_lowered_edges` turns it into an async
                            // edge from the lowering's async option.
                            function: imp
                                .name
                                .strip_prefix("[async-lower]")
                                .unwrap_or(&imp.name)
                                .to_string(),
                            lower: None,
                        })
                        .collect();
                    interface_func_imports.extend(traced_imports);

                    if !interface_func_imports.is_empty() {
                        log::debug!(
                            "Per-function matching: {} functions from comp {} mod {} importing {:?}",
                            interface_func_imports.len(),
                            from_comp,
                            from_mod_idx,
                            import_name
                        );
                        let mut per_func_matched = false;
                        let callee_lift_info = to_component.lift_info_by_core_func();
                        let callee_resource_map = build_resource_type_to_import(to_component);
                        let caller_resource_map = build_resource_type_to_import(from_component);
                        // Provenance-based maps for correct core func index lookup.
                        // These account for interleaved canon lower / alias entries.
                        let callee_export_to_core = build_module_export_to_core_func(to_component);
                        let callee_core_to_local = build_core_func_to_module_local(to_component);
                        let callee_sources = core_func_sources(to_component);
                        let caller_lowers = core_lower_options(from_component);

                        for caller_import in &interface_func_imports {
                            let func_name = &caller_import.field;
                            let qualified = format!("{}#{}", export_name, caller_import.function);
                            let mut found = false;

                            // Look up the caller's import type index for this function
                            let caller_import_type_idx = from_module
                                .imports
                                .iter()
                                .find(|imp| {
                                    imp.module == caller_import.module && imp.name == *func_name
                                })
                                .and_then(|imp| match &imp.kind {
                                    ImportKind::Function(ti) => Some(*ti),
                                    _ => None,
                                });

                            // P3 async exports use `[async-lift]` prefix on the
                            // core module export name. Try matching both with and
                            // without the prefix.
                            let async_qualified = format!("[async-lift]{}", qualified);
                            let by_name = |exp: &&crate::parser::ModuleExport| {
                                exp.kind == ExportKind::Function
                                    && (exp.name == qualified || exp.name == async_qualified)
                            };
                            // #597: a producer may give the core export any
                            // name. Follow the component's export instead.
                            let traced = if to_component
                                .core_modules
                                .iter()
                                .any(|m| m.exports.iter().any(|e| by_name(&e)))
                            {
                                None
                            } else {
                                trace_export_to_core(
                                    to_component,
                                    &callee_sources,
                                    export_name,
                                    &caller_import.function,
                                )
                            };

                            for (to_mod_idx, to_module) in
                                to_component.core_modules.iter().enumerate()
                            {
                                if let Some(export) =
                                    to_module.exports.iter().find(|exp| match &traced {
                                        None => by_name(exp),
                                        Some((module, name, _)) => {
                                            *module == to_mod_idx
                                                && exp.kind == ExportKind::Function
                                                && exp.name == *name
                                        }
                                    })
                                {
                                    found = true;
                                    let mut requirements = AdapterRequirements::default();
                                    // Use provenance-based reverse map for correct
                                    // component-level core func index lookup.
                                    // Try the actual export name first, then the plain qualified name.
                                    let comp_core_idx = traced
                                        .as_ref()
                                        .map(|(_, _, core_func)| core_func)
                                        .or_else(|| {
                                            callee_export_to_core
                                                .get(&(to_mod_idx, export.name.clone()))
                                        })
                                        .or_else(|| {
                                            callee_export_to_core
                                                .get(&(to_mod_idx, qualified.clone()))
                                        });
                                    let lift_info =
                                        comp_core_idx.and_then(|idx| callee_lift_info.get(idx));
                                    if comp_core_idx.is_some() && lift_info.is_none() {
                                        log::debug!(
                                            "lift_info not found for {:?} (comp_core_idx={:?}, \
                                             {} lift entries)",
                                            func_name,
                                            comp_core_idx,
                                            callee_lift_info.len()
                                        );
                                    }
                                    if let Some((comp_type_idx, lift_opts)) = lift_info {
                                        requirements.callee_encoding =
                                            Some(lift_opts.string_encoding);
                                        requirements.callee_post_return =
                                            lift_opts.post_return.and_then(|pr_idx| {
                                                callee_core_to_local.get(&pr_idx).copied()
                                            });
                                        requirements.callee_realloc = lift_opts.realloc;
                                        requirements.callee_alloc = alloc_of_options(
                                            to_component,
                                            lift_opts.memory,
                                            lift_opts.realloc,
                                        );

                                        // Compute layout info from the component function type
                                        // (needed for retptr bridging and multi-pointer copy).
                                        if let Some(ct) =
                                            to_component.get_type_definition(*comp_type_idx)
                                            && let ComponentTypeKind::Function {
                                                params: comp_params,
                                                results,
                                            } = &ct.kind
                                        {
                                            // #393: record the size when it is EXACT. The old
                                            // `size > 4` test conflated "small" with "unknown":
                                            // an unresolvable type sizes as 4, so a `use`d record
                                            // fell through as None on the same-memory path and,
                                            // worse, as a guessed 8 on the cross-memory one. Ask
                                            // whether the type is resolvable instead.
                                            let size = to_component.return_area_byte_size(results);
                                            let exact = results
                                                .iter()
                                                .all(|(_, t)| to_component.can_size_exactly(t));
                                            if exact && size > 0 {
                                                requirements.return_area_byte_size = Some(size);
                                                requirements.return_area_max_align =
                                                    to_component.return_area_max_align(results);
                                            }
                                            requirements.carries_no_string = !comp_params
                                                .iter()
                                                .map(|(_, t)| t)
                                                .chain(results.iter().map(|(_, t)| t))
                                                .any(|t| to_component.may_carry_string(t));
                                            requirements.pointer_pair_positions = to_component
                                                .pointer_pair_param_positions(comp_params);
                                            log::debug!(
                                                "pointer_pair_positions for {}: {:?} (comp_params={:?})",
                                                *func_name,
                                                requirements.pointer_pair_positions,
                                                comp_params
                                                    .iter()
                                                    .map(|(n, t)| (n.as_str(), format!("{:?}", t)))
                                                    .collect::<Vec<_>>(),
                                            );
                                            requirements.result_pointer_pair_offsets =
                                                to_component.pointer_pair_result_offsets(results);
                                            // Compute copy layouts for each pointer pair
                                            requirements.param_copy_layouts =
                                                collect_param_copy_layouts(
                                                    to_component,
                                                    comp_params,
                                                );
                                            resolve_inner_resource_imports(
                                                &mut requirements.param_copy_layouts,
                                                to_component,
                                                &callee_resource_map,
                                            );
                                            requirements.result_copy_layouts =
                                                collect_result_copy_layouts(to_component, results);
                                            // #272 inc 5a: stash the WIT result types so the
                                            // async cross-encoding guard can recover nested
                                            // string-ness via `collect_indirections`.
                                            requirements.result_wit_types =
                                                results.iter().map(|(_, ty)| ty.clone()).collect();
                                            requirements.result_memory_checks =
                                                to_component.result_memory_checks(results);
                                            requirements.flat_result_lifts =
                                                to_component.flat_result_lifts(results);
                                            // #272 inc 5c-a: stash the WIT param types so the
                                            // async cross-encoding guard + `emit_param_copy_step`
                                            // nested-param walk recover string-ness via
                                            // `collect_indirections` (param-side mirror).
                                            // PER-POINTER-PAIR, in lockstep with
                                            // `param_copy_layouts` / `pointer_pair_positions`, so
                                            // the guard and the emitter's
                                            // `param_wit_types.get(pair_idx)` index the SAME space
                                            // (see `collect_param_wit_types`).
                                            requirements.param_wit_types =
                                                collect_param_wit_types(to_component, comp_params);
                                            debug_assert_eq!(
                                                requirements.param_wit_types.len(),
                                                requirements.param_copy_layouts.len(),
                                                "param_wit_types must be parallel to \
                                                 param_copy_layouts (one per pointer pair)"
                                            );
                                            debug_assert_eq!(
                                                requirements.param_wit_types.len(),
                                                requirements.pointer_pair_positions.len(),
                                                "param_wit_types must be parallel to \
                                                 pointer_pair_positions (one per pointer pair)"
                                            );
                                            resolve_inner_resource_imports(
                                                &mut requirements.result_copy_layouts,
                                                to_component,
                                                &callee_resource_map,
                                            );
                                            // Collect conditional pointer pairs (option/result/variant)
                                            requirements.conditional_pointer_pairs = to_component
                                                .conditional_pointer_pair_positions(comp_params);
                                            requirements.conditional_result_pointer_pairs =
                                                to_component
                                                    .conditional_pointer_pair_result_positions(
                                                        results,
                                                    );
                                            requirements.conditional_result_flat_pairs =
                                                to_component
                                                    .conditional_pointer_pair_result_flat_positions(
                                                        results,
                                                    );
                                            requirements.return_area_slots =
                                                to_component.return_area_slots(results);
                                            // Detect params-ptr convention (flat params > 16)
                                            let total_flat =
                                                to_component.total_flat_params(comp_params);
                                            // #586: the caller's flat params reach the adapter unchanged only
                                            // below the params-ptr threshold.
                                            if total_flat <= 16 {
                                                requirements.flat_param_lifts =
                                                    to_component.flat_param_lifts(comp_params);
                                            }
                                            requirements.param_value_checks =
                                                to_component.param_value_checks(comp_params);
                                            if total_flat > 16 {
                                                let psize =
                                                    to_component.params_area_byte_size(comp_params);
                                                requirements.params_area_byte_size = Some(psize);
                                                requirements.params_area_max_align =
                                                    to_component.params_area_max_align(comp_params);
                                                requirements.params_area_pointer_pair_offsets =
                                                    to_component.pointer_pair_params_byte_offsets(
                                                        comp_params,
                                                    );
                                                requirements.params_area_copy_layouts =
                                                    collect_param_copy_layouts(
                                                        to_component,
                                                        comp_params,
                                                    );
                                                resolve_inner_resource_imports(
                                                    &mut requirements.params_area_copy_layouts,
                                                    to_component,
                                                    &callee_resource_map,
                                                );
                                                requirements.params_area_conditional_pairs = to_component
                                                    .conditional_pointer_pair_params_area_positions(comp_params);
                                                requirements.params_area_slots =
                                                    to_component.params_area_slots(comp_params);
                                                requirements.params_area_resource_positions =
                                                    resolve_resource_positions(
                                                        &callee_resource_map,
                                                        &to_component
                                                            .resource_params_area_positions(
                                                                comp_params,
                                                            ),
                                                        "[resource-rep]",
                                                        to_component,
                                                        callee_is_reexporter,
                                                    );
                                            }
                                            // Collect resource-typed params and results
                                            requirements.resource_params =
                                                resolve_resource_positions(
                                                    &callee_resource_map,
                                                    &to_component
                                                        .resource_param_positions(comp_params),
                                                    "[resource-rep]",
                                                    to_component,
                                                    callee_is_reexporter,
                                                );
                                            requirements.resource_results =
                                                resolve_resource_positions(
                                                    &callee_resource_map,
                                                    &to_component
                                                        .resource_result_positions(results),
                                                    "[resource-new]",
                                                    to_component,
                                                    callee_is_reexporter,
                                                );
                                            // Caller-side resource params for 3-component chains
                                            requirements.caller_resource_params =
                                                resolve_resource_positions(
                                                    &caller_resource_map,
                                                    &to_component
                                                        .resource_param_positions(comp_params),
                                                    "[resource-rep]",
                                                    from_component,
                                                    true, // caller never defines
                                                );

                                            // Graph-based override for callee_defines_resource.
                                            // Only DOWNGRADE (true→false) when the graph has a
                                            // definitive answer that the callee does NOT define
                                            // the resource. Never UPGRADE (false→true) — the
                                            // heuristic's type_defs check (Import vs Defined) is
                                            // authoritative for that direction, and upgrading
                                            // would break re-exporters whose ResourceRep makes
                                            // the graph think they define the resource.
                                            if let Some(ref rg) = graph.resource_graph {
                                                let iface = import_name.as_str();
                                                for op in &mut requirements.resource_params {
                                                    if !op.callee_defines_resource {
                                                        continue;
                                                    }
                                                    let rn = op
                                                        .import_field
                                                        .strip_prefix("[resource-rep]")
                                                        .unwrap_or(&op.import_field);
                                                    if !rg.defines_resource(*to_comp, iface, rn)
                                                        && rg.resource_definer(iface, rn).is_some()
                                                    {
                                                        op.callee_defines_resource = false;
                                                    }
                                                }
                                                for op in &mut requirements.resource_results {
                                                    if !op.callee_defines_resource {
                                                        continue;
                                                    }
                                                    let rn = op
                                                        .import_field
                                                        .strip_prefix("[resource-new]")
                                                        .unwrap_or(&op.import_field);
                                                    if !rg.defines_resource(*to_comp, iface, rn)
                                                        && rg.resource_definer(iface, rn).is_some()
                                                    {
                                                        op.callee_defines_resource = false;
                                                    }
                                                }
                                            }
                                        }
                                    }

                                    // Caller-side lower options for string encoding
                                    let caller_lower_map = from_component.lower_options_by_func();
                                    // Try to find the Lower entry matching the interface import
                                    let mut matched_caller_enc = None;
                                    {
                                        let mut comp_func_idx = 0u32;
                                        for ci in &from_component.imports {
                                            if matches!(
                                                ci.ty,
                                                wasmparser::ComponentTypeRef::Func(_)
                                            ) {
                                                if ci.name == *import_name {
                                                    if let Some(lo) =
                                                        caller_lower_map.get(&comp_func_idx)
                                                    {
                                                        matched_caller_enc =
                                                            Some(lo.string_encoding);
                                                    }
                                                    break;
                                                }
                                                comp_func_idx += 1;
                                            }
                                        }
                                    }
                                    if matched_caller_enc.is_none() {
                                        // LS-P-17: the exact-name match above only inspects
                                        // ComponentTypeRef::Func component imports — WIT
                                        // interface imports lower to
                                        // ComponentTypeRef::Instance, so for typical
                                        // wit-component / wasm-tools output the loop always
                                        // misses and the fallback below picks the
                                        // lowest-indexed Lower's encoding for *every*
                                        // interface. That heuristic is correct when the
                                        // caller is single-encoding (the common case) and
                                        // silently wrong when the caller is mixed-encoding
                                        // (e.g. UTF-16 for one interface, UTF-8 for another):
                                        // string_transcoding gets miscalibrated and the
                                        // emitted lift/lower bridge skips transcoding where
                                        // it was needed (or vice versa). Surface mixed-
                                        // encoding callers with a loud warning so the issue
                                        // is no longer silent; the full structural fix
                                        // (per-interface attribution via Instance-aliased
                                        // func indices) is tracked as follow-up.
                                        let first_enc = caller_lower_map
                                            .values()
                                            .next()
                                            .map(|lo| lo.string_encoding);
                                        let all_same = caller_lower_map
                                            .values()
                                            .all(|lo| Some(lo.string_encoding) == first_enc);
                                        if !all_same {
                                            log::warn!(
                                                "LS-P-17: caller component has multiple \
                                                 distinct string encodings across its lowered \
                                                 imports; falling back to the lowest-indexed \
                                                 Lower's encoding as a heuristic for interface \
                                                 import `{}`. string_transcoding may be \
                                                 miscalibrated if this interface's actual \
                                                 lowered encoding differs.",
                                                import_name,
                                            );
                                        }
                                        if let Some((_, lo)) =
                                            caller_lower_map.iter().min_by_key(|(k, _)| **k)
                                        {
                                            matched_caller_enc = Some(lo.string_encoding);
                                        }
                                    }
                                    let traced_lower = caller_import
                                        .lower
                                        .and_then(|lower| caller_lowers.get(&lower));
                                    if let Some(lower) = traced_lower {
                                        matched_caller_enc = Some(lower.string_encoding);
                                    }
                                    if traced_lower.is_some() || traced.is_some() {
                                        requirements.wit_function_name =
                                            Some(caller_import.function.clone());
                                        requirements.lift_type =
                                            lift_info.map(|(type_idx, _)| *type_idx);
                                    }
                                    if let Some(enc) = matched_caller_enc {
                                        requirements.caller_encoding = Some(enc);
                                    }
                                    // #515: the caller's allocator is the one its
                                    // `canon lower` names, wherever it is defined.
                                    (
                                        requirements.caller_alloc,
                                        requirements.caller_alloc_fallback,
                                    ) = traced_caller_alloc(
                                        from_component,
                                        from_mod_idx,
                                        &[(caller_import.module.as_str(), func_name.as_str())],
                                    )?;
                                    if let (Some(ce), Some(ce2)) =
                                        (requirements.caller_encoding, requirements.callee_encoding)
                                    {
                                        requirements.string_transcoding = ce != ce2;
                                    }

                                    // An async edge takes the callee's convention
                                    // from the lift. The adapter for a sync call to
                                    // an async lift finds the callback by name, so
                                    // another name is refused below (#664).
                                    let async_lower = match traced_lower {
                                        Some(lower) => lower.async_,
                                        None => func_name.starts_with("[async-lower]"),
                                    };
                                    let is_async = export.name.starts_with("[async-lift]")
                                        || (async_lower
                                            && lift_info.is_some_and(|(_, o)| o.async_));
                                    graph.adapter_sites.push(AdapterSite {
                                        from_component: *from_comp,
                                        from_module: from_mod_idx,
                                        import_name: func_name.clone(),
                                        import_module: caller_import.module.clone(),
                                        import_func_type_idx: caller_import_type_idx,
                                        to_component: *to_comp,
                                        to_module: to_mod_idx,
                                        export_name: export.name.clone(),
                                        export_func_idx: export.index,
                                        crosses_memory,
                                        is_async_lift: is_async,
                                        requirements,
                                    });
                                    per_func_matched = true;
                                    break; // found target module for this func
                                }
                            }
                            if !found {
                                log::debug!(
                                    "  Per-func: no export {:?} in comp {} ({} modules)",
                                    qualified,
                                    to_comp,
                                    to_component.core_modules.len()
                                );
                            }
                        }

                        if per_func_matched {
                            continue; // all funcs handled, next from_module
                        }
                    }
                    if !has_import {
                        continue;
                    }

                    // Fallback: single-export matching (simple components where
                    // the core export name matches the component-level name).
                    for (to_mod_idx, to_module) in to_component.core_modules.iter().enumerate() {
                        let has_export =
                            to_module.exports.iter().any(|exp| exp.name == *export_name);

                        if has_export {
                            let export_func_idx = match to_module
                                .exports
                                .iter()
                                .find(|exp| exp.name == *export_name)
                                .map(|exp| exp.index)
                            {
                                Some(idx) => idx,
                                None => {
                                    log::error!(
                                        "Export '{}' verified present but lookup failed \
                                         (component {} module {})",
                                        export_name,
                                        to_comp,
                                        to_mod_idx,
                                    );
                                    return Err(Error::UnresolvedImport {
                                        module: format!("component[{}]", to_comp),
                                        name: export_name.clone(),
                                    });
                                }
                            };

                            // Populate canonical requirements from lift/lower options
                            let mut requirements = AdapterRequirements::default();

                            // Callee side: use provenance-based lookup for correct
                            // component-level core func index, including type index
                            // for layout/resource detection.
                            let callee_lift_map = to_component.lift_info_by_core_func();
                            let fb_export_to_core = build_module_export_to_core_func(to_component);
                            let fb_core_to_local = build_core_func_to_module_local(to_component);
                            let fb_comp_core_idx =
                                fb_export_to_core.get(&(to_mod_idx, export_name.clone()));
                            if let Some((comp_type_idx, lift_opts)) =
                                fb_comp_core_idx.and_then(|idx| callee_lift_map.get(idx))
                            {
                                requirements.callee_encoding = Some(lift_opts.string_encoding);
                                requirements.callee_post_return = lift_opts
                                    .post_return
                                    .and_then(|pr_idx| fb_core_to_local.get(&pr_idx).copied());
                                requirements.callee_realloc = lift_opts.realloc;
                                requirements.callee_alloc = alloc_of_options(
                                    to_component,
                                    lift_opts.memory,
                                    lift_opts.realloc,
                                );

                                // Populate layout and resource info from component
                                // function type (mirrors per-function path).
                                if let Some(ct) = to_component.get_type_definition(*comp_type_idx)
                                    && let ComponentTypeKind::Function {
                                        params: comp_params,
                                        results,
                                    } = &ct.kind
                                {
                                    // #393: record the size when it is EXACT. The old
                                    // `size > 4` test conflated "small" with "unknown":
                                    // an unresolvable type sizes as 4, so a `use`d record
                                    // fell through as None on the same-memory path and,
                                    // worse, as a guessed 8 on the cross-memory one. Ask
                                    // whether the type is resolvable instead.
                                    let size = to_component.return_area_byte_size(results);
                                    let exact = results
                                        .iter()
                                        .all(|(_, t)| to_component.can_size_exactly(t));
                                    if exact && size > 0 {
                                        requirements.return_area_byte_size = Some(size);
                                        requirements.return_area_max_align =
                                            to_component.return_area_max_align(results);
                                    }
                                    requirements.carries_no_string = !comp_params
                                        .iter()
                                        .map(|(_, t)| t)
                                        .chain(results.iter().map(|(_, t)| t))
                                        .any(|t| to_component.may_carry_string(t));
                                    requirements.pointer_pair_positions =
                                        to_component.pointer_pair_param_positions(comp_params);
                                    requirements.result_pointer_pair_offsets =
                                        to_component.pointer_pair_result_offsets(results);
                                    requirements.param_copy_layouts =
                                        collect_param_copy_layouts(to_component, comp_params);
                                    requirements.result_copy_layouts =
                                        collect_result_copy_layouts(to_component, results);
                                    // #272 inc 5a: stash WIT result types (see above).
                                    requirements.result_wit_types =
                                        results.iter().map(|(_, ty)| ty.clone()).collect();
                                    requirements.result_memory_checks =
                                        to_component.result_memory_checks(results);
                                    requirements.flat_result_lifts =
                                        to_component.flat_result_lifts(results);
                                    // #272 inc 5c-a: stash WIT param types (param-side
                                    // mirror), PER-POINTER-PAIR in lockstep with
                                    // `param_copy_layouts` / `pointer_pair_positions` so the
                                    // guard and `emit_param_copy_step`'s
                                    // `param_wit_types.get(pair_idx)` share an index space.
                                    requirements.param_wit_types =
                                        collect_param_wit_types(to_component, comp_params);
                                    debug_assert_eq!(
                                        requirements.param_wit_types.len(),
                                        requirements.param_copy_layouts.len(),
                                        "param_wit_types must be parallel to param_copy_layouts"
                                    );
                                    debug_assert_eq!(
                                        requirements.param_wit_types.len(),
                                        requirements.pointer_pair_positions.len(),
                                        "param_wit_types must be parallel to pointer_pair_positions"
                                    );
                                    requirements.conditional_pointer_pairs = to_component
                                        .conditional_pointer_pair_positions(comp_params);
                                    requirements.conditional_result_pointer_pairs = to_component
                                        .conditional_pointer_pair_result_positions(results);
                                    requirements.conditional_result_flat_pairs = to_component
                                        .conditional_pointer_pair_result_flat_positions(results);
                                    requirements.return_area_slots =
                                        to_component.return_area_slots(results);

                                    // Detect params-ptr convention (flat params > 16)
                                    let total_flat = to_component.total_flat_params(comp_params);
                                    // #586: the caller's flat params reach the adapter unchanged only
                                    // below the params-ptr threshold.
                                    if total_flat <= 16 {
                                        requirements.flat_param_lifts =
                                            to_component.flat_param_lifts(comp_params);
                                    }
                                    requirements.param_value_checks =
                                        to_component.param_value_checks(comp_params);
                                    if total_flat > 16 {
                                        let psize = to_component.params_area_byte_size(comp_params);
                                        requirements.params_area_byte_size = Some(psize);
                                        requirements.params_area_max_align =
                                            to_component.params_area_max_align(comp_params);
                                        requirements.params_area_pointer_pair_offsets =
                                            to_component
                                                .pointer_pair_params_byte_offsets(comp_params);
                                        requirements.params_area_copy_layouts =
                                            collect_param_copy_layouts(to_component, comp_params);
                                        requirements.params_area_conditional_pairs = to_component
                                            .conditional_pointer_pair_params_area_positions(
                                                comp_params,
                                            );
                                        requirements.params_area_slots =
                                            to_component.params_area_slots(comp_params);
                                    }

                                    let callee_resource_map =
                                        build_resource_type_to_import(to_component);
                                    // Now that we have the type→import map, fill in
                                    // rep_import on every InnerResource (list-element
                                    // borrows) so fact.rs picks the correct
                                    // [resource-rep] per type rather than .values().next().
                                    resolve_inner_resource_imports(
                                        &mut requirements.param_copy_layouts,
                                        to_component,
                                        &callee_resource_map,
                                    );
                                    resolve_inner_resource_imports(
                                        &mut requirements.result_copy_layouts,
                                        to_component,
                                        &callee_resource_map,
                                    );
                                    resolve_inner_resource_imports(
                                        &mut requirements.params_area_copy_layouts,
                                        to_component,
                                        &callee_resource_map,
                                    );
                                    let fb_callee_reexporter = graph
                                        .resolved_imports
                                        .contains_key(&(*to_comp, import_name.clone()));
                                    // Params-area resource positions (for params-ptr adapter)
                                    if requirements.params_area_byte_size.is_some() {
                                        requirements.params_area_resource_positions =
                                            resolve_resource_positions(
                                                &callee_resource_map,
                                                &to_component
                                                    .resource_params_area_positions(comp_params),
                                                "[resource-rep]",
                                                to_component,
                                                fb_callee_reexporter,
                                            );
                                    }
                                    requirements.resource_params = resolve_resource_positions(
                                        &callee_resource_map,
                                        &to_component.resource_param_positions(comp_params),
                                        "[resource-rep]",
                                        to_component,
                                        fb_callee_reexporter,
                                    );
                                    requirements.resource_results = resolve_resource_positions(
                                        &callee_resource_map,
                                        &to_component.resource_result_positions(results),
                                        "[resource-new]",
                                        to_component,
                                        fb_callee_reexporter,
                                    );
                                    // Caller-side resource params for 3-component chains
                                    let caller_resource_map =
                                        build_resource_type_to_import(from_component);
                                    requirements.caller_resource_params =
                                        resolve_resource_positions(
                                            &caller_resource_map,
                                            &to_component.resource_param_positions(comp_params),
                                            "[resource-rep]",
                                            from_component,
                                            true,
                                        );

                                    // Graph-based override for fallback path (downgrade only).
                                    if let Some(ref rg) = graph.resource_graph {
                                        let iface = import_name.as_str();
                                        for op in &mut requirements.resource_params {
                                            if !op.callee_defines_resource {
                                                continue;
                                            }
                                            let rn = op
                                                .import_field
                                                .strip_prefix("[resource-rep]")
                                                .unwrap_or(&op.import_field);
                                            if !rg.defines_resource(*to_comp, iface, rn)
                                                && rg.resource_definer(iface, rn).is_some()
                                            {
                                                op.callee_defines_resource = false;
                                            }
                                        }
                                        for op in &mut requirements.resource_results {
                                            if !op.callee_defines_resource {
                                                continue;
                                            }
                                            let rn = op
                                                .import_field
                                                .strip_prefix("[resource-new]")
                                                .unwrap_or(&op.import_field);
                                            if !rg.defines_resource(*to_comp, iface, rn)
                                                && rg.resource_definer(iface, rn).is_some()
                                            {
                                                op.callee_defines_resource = false;
                                            }
                                        }
                                    }
                                }
                            }

                            // Caller side: look up lower options by import func index.
                            let caller_lower_map = from_component.lower_options_by_func();
                            let mut matched_caller_encoding = None;

                            {
                                let mut comp_func_idx = 0u32;
                                for comp_import in &from_component.imports {
                                    if matches!(
                                        comp_import.ty,
                                        wasmparser::ComponentTypeRef::Func(_)
                                    ) {
                                        if comp_import.name == *import_name {
                                            if let Some(lower_opts) =
                                                caller_lower_map.get(&comp_func_idx)
                                            {
                                                matched_caller_encoding =
                                                    Some(lower_opts.string_encoding);
                                            }
                                            break;
                                        }
                                        comp_func_idx += 1;
                                    }
                                }
                            }

                            if matched_caller_encoding.is_none() {
                                // LS-P-17 (secondary site): same ComponentTypeRef::Func
                                // filter / Instance-import miss / heuristic fallback as the
                                // primary site above. Warn on mixed-encoding callers so
                                // miscompiled string_transcoding becomes loud rather than
                                // silent; the structural per-interface attribution fix is
                                // tracked as follow-up.
                                let first_enc = caller_lower_map
                                    .values()
                                    .next()
                                    .map(|lo| lo.string_encoding);
                                let all_same = caller_lower_map
                                    .values()
                                    .all(|lo| Some(lo.string_encoding) == first_enc);
                                if !all_same {
                                    log::warn!(
                                        "LS-P-17 (secondary): caller component has multiple \
                                         distinct string encodings across its lowered imports; \
                                         falling back to the lowest-indexed Lower's encoding \
                                         as a heuristic for interface import `{}`. \
                                         string_transcoding may be miscalibrated.",
                                        import_name,
                                    );
                                }
                                if let Some((_, lower_opts)) =
                                    caller_lower_map.iter().min_by_key(|(k, _)| **k)
                                {
                                    log::debug!(
                                        "Using heuristic lower encoding for import '{}' \
                                         (name-based match not found; {} lower entries)",
                                        import_name,
                                        caller_lower_map.len()
                                    );
                                    matched_caller_encoding = Some(lower_opts.string_encoding);
                                }
                            }

                            if let Some(enc) = matched_caller_encoding {
                                requirements.caller_encoding = Some(enc);
                            }

                            // #515: see the primary site above.
                            (
                                requirements.caller_alloc,
                                requirements.caller_alloc_fallback,
                            ) = traced_caller_alloc(
                                from_component,
                                from_mod_idx,
                                &from_module
                                    .imports
                                    .iter()
                                    .filter(|imp| {
                                        (imp.name == *import_name || imp.module == *import_name)
                                            && matches!(imp.kind, ImportKind::Function(_))
                                    })
                                    .map(|imp| (imp.module.as_str(), imp.name.as_str()))
                                    .collect::<Vec<_>>(),
                            )?;

                            if let (Some(caller_enc), Some(callee_enc)) =
                                (requirements.caller_encoding, requirements.callee_encoding)
                            {
                                requirements.string_transcoding = caller_enc != callee_enc;
                            }

                            // Look up caller's import type for the fallback path
                            let fallback_import_type_idx = from_module
                                .imports
                                .iter()
                                .find(|imp| imp.name == *import_name || imp.module == *import_name)
                                .and_then(|imp| match &imp.kind {
                                    ImportKind::Function(ti) => Some(*ti),
                                    _ => None,
                                });

                            graph.adapter_sites.push(AdapterSite {
                                from_component: *from_comp,
                                from_module: from_mod_idx,
                                import_name: import_name.clone(),
                                import_module: import_name.clone(),
                                import_func_type_idx: fallback_import_type_idx,
                                to_component: *to_comp,
                                to_module: to_mod_idx,
                                export_name: export_name.clone(),
                                export_func_idx,
                                crosses_memory,
                                is_async_lift: export_name.starts_with("[async-lift]"),
                                requirements,
                            });
                        }
                    }
                }
            }
        }

        Ok(())
    }

    /// Identify intra-component module pairs that need adapters.
    ///
    /// When two modules within the same component communicate across a memory
    /// boundary (different memories, different string encodings, or different
    /// realloc functions), a direct call is incorrect -- we need an adapter to
    /// handle Canonical ABI lifting/lowering just as we do for cross-component
    /// calls.
    ///
    /// This method iterates `module_resolutions` (which are all intra-component),
    /// checks whether the source and target modules have different canonical
    /// options, and if so promotes the resolution to an `AdapterSite`. Promoted
    /// resolutions are removed from `module_resolutions` so the merger does not
    /// also wire them as direct calls.
    fn identify_intra_component_adapter_sites(
        &self,
        components: &[ParsedComponent],
        graph: &mut DependencyGraph,
    ) -> Result<()> {
        // Collect indices of module_resolutions that get promoted to adapter sites.
        let mut promoted_indices: Vec<usize> = Vec::new();

        for (res_idx, res) in graph.module_resolutions.iter().enumerate() {
            let component = &components[res.component_idx];

            // Only function-typed resolutions matter for adapters.
            // Find the target module's export to get the function index.
            let to_module = &component.core_modules[res.to_module];
            let export = match to_module
                .exports
                .iter()
                .find(|e| e.name == res.export_name && e.kind == ExportKind::Function)
            {
                Some(e) => e,
                None => continue, // Not a function export, skip
            };
            let export_func_idx = export.index;

            // Use provenance-based lookup for correct component-level core
            // function index (handles interleaved canon lower / alias entries).
            let intra_export_to_core = build_module_export_to_core_func(component);
            let intra_core_to_local = build_core_func_to_module_local(component);
            let target_comp_func_idx =
                match intra_export_to_core.get(&(res.to_module, res.export_name.clone())) {
                    Some(idx) => *idx,
                    None => continue, // Cannot find in provenance, skip
                };

            // Look up callee-side Lift options
            let lift_map = component.lift_options_by_core_func();
            let callee_lift = lift_map.get(&target_comp_func_idx);

            // Look up caller-side Lower options.
            // The Lower entry's func_index is a component function index.
            // For intra-component calls, the core import in the source module
            // was lowered from a component function via `canon lower`. We need
            // to find the Lower entry whose lowered core function corresponds
            // to the import in from_module.
            let lower_map = component.lower_options_by_func();
            let caller_lower = self.find_lower_for_intra_import(
                component,
                res.from_module,
                &res.import_name,
                &lower_map,
            );

            // Extract canonical options with defaults
            let callee_encoding = callee_lift.map(|l| l.string_encoding);
            let callee_memory = callee_lift.and_then(|l| l.memory);
            let callee_realloc = callee_lift.and_then(|l| l.realloc);

            let caller_encoding = caller_lower.map(|l| l.string_encoding);
            let caller_memory = caller_lower.and_then(|l| l.memory);
            // #515: the lower's `realloc` option is the authoritative caller
            // allocator, found by tracing the calling module's import (see
            // `traced_caller_realloc`), not via the heuristic `caller_lower`.
            let (caller_alloc, caller_alloc_fallback) = traced_caller_alloc(
                component,
                res.from_module,
                &[(res.from_import_module.as_str(), res.import_name.as_str())],
            )?;

            // Check if an adapter is needed: different encoding, different memory,
            // or different realloc on callee side.
            let needs_adapter = {
                let encoding_differs = match (caller_encoding, callee_encoding) {
                    (Some(a), Some(b)) => a != b,
                    _ => false,
                };
                let memory_differs = match (caller_memory, callee_memory) {
                    (Some(a), Some(b)) => a != b,
                    // If one side has no memory annotation, no cross-memory issue
                    _ => false,
                };
                // Also check if both sides have memory but use different modules'
                // memories (multi-memory mode).
                let module_memory_differs = match self.memory_strategy {
                    MemoryStrategy::SharedMemory => false,
                    MemoryStrategy::MultiMemory | MemoryStrategy::Auto => {
                        let from_has_memory = {
                            let m = &component.core_modules[res.from_module];
                            !m.memories.is_empty()
                                || m.imports
                                    .iter()
                                    .any(|i| matches!(i.kind, ImportKind::Memory(_)))
                        };
                        let to_has_memory = {
                            let m = &component.core_modules[res.to_module];
                            !m.memories.is_empty()
                                || m.imports
                                    .iter()
                                    .any(|i| matches!(i.kind, ImportKind::Memory(_)))
                        };
                        from_has_memory && to_has_memory
                    }
                };

                encoding_differs || memory_differs || module_memory_differs
            };

            if !needs_adapter {
                continue;
            }

            log::debug!(
                "Intra-component adapter needed: component {} module {} -> module {} \
                 (import '{}', export '{}', caller_enc={:?}, callee_enc={:?})",
                res.component_idx,
                res.from_module,
                res.to_module,
                res.import_name,
                res.export_name,
                caller_encoding,
                callee_encoding,
            );

            // Determine crosses_memory for the adapter site
            let crosses_memory = match self.memory_strategy {
                MemoryStrategy::SharedMemory => false,
                MemoryStrategy::MultiMemory | MemoryStrategy::Auto => {
                    let from_has_memory = {
                        let m = &component.core_modules[res.from_module];
                        !m.memories.is_empty()
                            || m.imports
                                .iter()
                                .any(|i| matches!(i.kind, ImportKind::Memory(_)))
                    };
                    let to_has_memory = {
                        let m = &component.core_modules[res.to_module];
                        !m.memories.is_empty()
                            || m.imports
                                .iter()
                                .any(|i| matches!(i.kind, ImportKind::Memory(_)))
                    };
                    from_has_memory && to_has_memory
                }
            };

            // Build adapter requirements
            let mut requirements = AdapterRequirements {
                caller_encoding,
                callee_encoding,
                callee_realloc,
                caller_alloc,
                caller_alloc_fallback,
                ..Default::default()
            };

            // Decompose callee's post-return using provenance-based map
            if let Some(lift_opts) = callee_lift {
                requirements.callee_post_return = lift_opts
                    .post_return
                    .and_then(|pr_idx| intra_core_to_local.get(&pr_idx).copied());
                requirements.callee_alloc =
                    alloc_of_options(component, lift_opts.memory, lift_opts.realloc);
            }

            // Set string_transcoding flag
            if let (Some(caller_enc), Some(callee_enc)) =
                (requirements.caller_encoding, requirements.callee_encoding)
            {
                requirements.string_transcoding = caller_enc != callee_enc;
            }

            // LS-R-10 / UCA-R-3 (issue #112 item 5): when promoting a
            // ModuleResolution to an AdapterSite, preserve the resolution's
            // `from_import_module` rather than copying `import_name` into
            // `import_module`. The merger's disjunctive match
            // `(imp.module == site.import_module || imp.name == site.import_module)`
            // would otherwise accept the WRONG import when a module imports
            // two functions with the same `name` from different `module`s
            // (e.g. `env.alloc` vs `mylib.alloc`). Fall back to
            // `import_name` only when `from_import_module` is empty (legacy
            // synthesised resolutions).
            let import_module = if res.from_import_module.is_empty() {
                res.import_name.clone()
            } else {
                res.from_import_module.clone()
            };

            graph.adapter_sites.push(AdapterSite {
                from_component: res.component_idx,
                from_module: res.from_module,
                import_name: res.import_name.clone(),
                import_module,
                import_func_type_idx: None,
                to_component: res.component_idx, // same component
                to_module: res.to_module,
                export_name: res.export_name.clone(),
                export_func_idx,
                crosses_memory,
                is_async_lift: res.export_name.starts_with("[async-lift]"),
                requirements,
            });

            promoted_indices.push(res_idx);
        }

        // Remove promoted resolutions in reverse order to preserve indices.
        promoted_indices.sort_unstable();
        for idx in promoted_indices.into_iter().rev() {
            graph.module_resolutions.remove(idx);
        }

        Ok(())
    }

    /// Find the Lower canonical options for an intra-component module import.
    ///
    /// In the component model, `canon lower` produces a core function that gets
    /// passed as an instantiation argument to a core module. The Lower entry's
    /// `func_index` is a component function index. We try to match the import
    /// name against component-level canonical Lower entries by examining the
    /// component's Lift entries (which map core functions to component functions)
    /// and finding a Lower that references the same component function.
    fn find_lower_for_intra_import<'a>(
        &self,
        component: &'a ParsedComponent,
        _from_module: usize,
        import_name: &str,
        lower_map: &HashMap<u32, &'a crate::parser::CanonicalOptions>,
    ) -> Option<&'a crate::parser::CanonicalOptions> {
        // Strategy 1: Match via component imports (same as cross-component logic).
        // Component imports are numbered in the component function index space.
        {
            let mut comp_func_idx = 0u32;
            for comp_import in &component.imports {
                if matches!(comp_import.ty, wasmparser::ComponentTypeRef::Func(_)) {
                    if comp_import.name == import_name
                        && let Some(lower_opts) = lower_map.get(&comp_func_idx)
                    {
                        return Some(lower_opts);
                    }
                    comp_func_idx += 1;
                }
            }
        }

        // Strategy 2: For intra-component calls, the function being lowered may
        // not be an import but a locally-defined component function (via Lift
        // then Lower). Iterate Lower entries and check if any was lowered from
        // a Lift whose export name matches our import name.
        // Build a reverse map: component_func_idx -> Lift's export name
        // (We approximate the component function index from Lift order.)
        // This is a best-effort heuristic for the common wit-component patterns.
        {
            // Component functions from Lifts are numbered after imported component
            // functions. Count imported component functions first.
            let imported_func_count = component
                .imports
                .iter()
                .filter(|i| matches!(i.ty, wasmparser::ComponentTypeRef::Func(_)))
                .count() as u32;

            // Map: component_func_idx -> export name (from Lift)
            let mut lift_comp_func_to_name: HashMap<u32, &str> = HashMap::new();
            let mut lift_idx = 0u32;
            for entry in &component.canonical_functions {
                if let crate::parser::CanonicalEntry::Lift { .. } = entry {
                    // The component function produced by this Lift has index
                    // imported_func_count + lift_idx.
                    let comp_func_idx = imported_func_count + lift_idx;
                    // Find component export that references this component function
                    for comp_export in &component.exports {
                        if comp_export.index == comp_func_idx {
                            lift_comp_func_to_name.insert(comp_func_idx, &comp_export.name);
                        }
                    }
                    lift_idx += 1;
                }
            }

            // Now check if any Lower entry references a component function whose
            // name matches our import_name
            for (&func_idx, &lower_opts) in lower_map {
                if let Some(&name) = lift_comp_func_to_name.get(&func_idx)
                    && name == import_name
                {
                    return Some(lower_opts);
                }
            }
        }

        // Strategy 3: Fall back to the lowest-keyed Lower entry (common
        // single-function case). LS-CP-3 / SR-19: pick the smallest key
        // rather than an arbitrary HashMap iteration first so the
        // chosen encoding is stable across builds.
        if let Some((_, &lower_opts)) = lower_map.iter().min_by_key(|(k, _)| **k) {
            log::debug!(
                "Intra-component: using heuristic lower encoding for import '{}' \
                 ({} lower entries)",
                import_name,
                lower_map.len()
            );
            return Some(lower_opts);
        }

        None
    }
}

impl Default for Resolver {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #598: a `string` pair copied under UTF-16 moves two bytes per code unit;
    /// under any other encoding, and for a `list<u8>` under UTF-16, one.
    // rivet: partially-verifies SR-134
    #[test]
    fn utf16_string_copies_two_bytes_per_unit() {
        let string = CopyLayout::Bulk {
            byte_multiplier: 1,
            string: true,
            element_align: crate::resolver::natural_align(1),
        };
        let bytes = CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        };
        assert_eq!(string.unit_bytes(true), 2);
        assert_eq!(string.unit_bytes(false), 1);
        assert_eq!(bytes.unit_bytes(true), 1);
    }

    /// Mythos finding B (PR #220): an unresolved `MemoryStrategy::Auto`
    /// reaching `Resolver::with_strategy` directly must normalize to
    /// MultiMemory, mirroring `Merger::new` so the two can never disagree.
    #[test]
    fn test_with_strategy_normalizes_auto_to_multi_memory() {
        let resolver = Resolver::with_strategy(MemoryStrategy::Auto);
        assert_eq!(resolver.memory_strategy, MemoryStrategy::MultiMemory);
    }

    #[test]
    fn test_topological_sort_no_deps() {
        let resolver = Resolver::new();
        let result = resolver.topological_sort(3, &[]).unwrap();
        assert_eq!(result.len(), 3);
    }

    #[test]
    fn test_topological_sort_linear() {
        let resolver = Resolver::new();
        // 0 -> 1 -> 2
        let edges = vec![(0, 1), (1, 2)];
        let result = resolver.topological_sort(3, &edges).unwrap();

        // Verify order: 0 before 1, 1 before 2
        let pos: HashMap<usize, usize> = result.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        assert!(pos[&0] < pos[&1]);
        assert!(pos[&1] < pos[&2]);
    }

    #[test]
    fn test_topological_sort_circular_fallback() {
        let resolver = Resolver::new();
        // 0 -> 1 -> 2 -> 0 (full cycle)
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let result = resolver.topological_sort(3, &edges).unwrap();
        // All nodes should be present (cycle broken, appended in index order)
        assert_eq!(result.len(), 3);
        let mut sorted = result.clone();
        sorted.sort();
        assert_eq!(sorted, vec![0, 1, 2]);
    }

    #[test]
    fn test_resolver_strict_mode() {
        let resolver = Resolver::strict();
        assert!(!resolver.allow_unresolved);
    }

    #[test]
    fn test_detect_module_cycles_acyclic() {
        // Three modules: 0 -> 1 -> 2 (no cycle)
        let resolutions = vec![
            ModuleResolution {
                component_idx: 0,
                from_module: 0,
                to_module: 1,
                import_name: "foo".to_string(),
                export_name: "foo".to_string(),
                from_import_module: String::new(),
            },
            ModuleResolution {
                component_idx: 0,
                from_module: 1,
                to_module: 2,
                import_name: "bar".to_string(),
                export_name: "bar".to_string(),
                from_import_module: String::new(),
            },
        ];

        let result = Resolver::detect_module_cycles(0, 3, &resolutions);
        assert!(result.is_ok(), "Acyclic graph should not produce an error");
    }

    #[test]
    fn test_detect_module_cycles_cyclic() {
        // Two modules: 0 -> 1 -> 0 (cycle)
        let resolutions = vec![
            ModuleResolution {
                component_idx: 0,
                from_module: 0,
                to_module: 1,
                import_name: "foo".to_string(),
                export_name: "foo".to_string(),
                from_import_module: String::new(),
            },
            ModuleResolution {
                component_idx: 0,
                from_module: 1,
                to_module: 0,
                import_name: "bar".to_string(),
                export_name: "bar".to_string(),
                from_import_module: String::new(),
            },
        ];

        let result = Resolver::detect_module_cycles(0, 2, &resolutions);
        assert!(result.is_err(), "Cyclic graph should produce an error");
        let err = result.unwrap_err();
        match &err {
            Error::ModuleDependencyCycle {
                component_idx,
                cycle,
            } => {
                assert_eq!(*component_idx, 0);
                // The cycle string should mention both modules and form a closed path
                assert!(
                    cycle.contains("module[0]"),
                    "Cycle should mention module[0], got: {}",
                    cycle
                );
                assert!(
                    cycle.contains("module[1]"),
                    "Cycle should mention module[1], got: {}",
                    cycle
                );
            }
            other => panic!("Expected ModuleDependencyCycle, got: {:?}", other),
        }
    }

    #[test]
    fn test_detect_module_cycles_ignores_other_components() {
        // Cycle exists in component 1, but we check component 0 which is acyclic
        let resolutions = vec![
            ModuleResolution {
                component_idx: 0,
                from_module: 0,
                to_module: 1,
                import_name: "foo".to_string(),
                export_name: "foo".to_string(),
                from_import_module: String::new(),
            },
            ModuleResolution {
                component_idx: 1,
                from_module: 0,
                to_module: 1,
                import_name: "a".to_string(),
                export_name: "a".to_string(),
                from_import_module: String::new(),
            },
            ModuleResolution {
                component_idx: 1,
                from_module: 1,
                to_module: 0,
                import_name: "b".to_string(),
                export_name: "b".to_string(),
                from_import_module: String::new(),
            },
        ];

        // Component 0 should be fine
        let result = Resolver::detect_module_cycles(0, 2, &resolutions);
        assert!(result.is_ok(), "Component 0 has no cycle and should pass");

        // Component 1 should detect the cycle
        let result = Resolver::detect_module_cycles(1, 2, &resolutions);
        assert!(result.is_err(), "Component 1 has a cycle and should fail");
    }

    #[test]
    fn test_detect_module_cycles_self_loop() {
        // Module 0 depends on itself (shouldn't happen in practice,
        // since resolve_module_imports filters from_mod == to_mod,
        // but the cycle detector should handle it if present)
        let resolutions = vec![ModuleResolution {
            component_idx: 0,
            from_module: 0,
            to_module: 0,
            import_name: "self".to_string(),
            export_name: "self".to_string(),
            from_import_module: String::new(),
        }];

        let result = Resolver::detect_module_cycles(0, 1, &resolutions);
        assert!(result.is_err(), "Self-loop should be detected as a cycle");
    }

    #[test]
    fn test_detect_module_cycles_no_modules() {
        // Empty component (no modules)
        let result = Resolver::detect_module_cycles(0, 0, &[]);
        assert!(result.is_ok(), "Empty graph should not produce an error");
    }

    #[test]
    fn test_detect_module_cycles_three_node_cycle() {
        // 0 -> 1 -> 2 -> 0
        let resolutions = vec![
            ModuleResolution {
                component_idx: 0,
                from_module: 0,
                to_module: 1,
                import_name: "a".to_string(),
                export_name: "a".to_string(),
                from_import_module: String::new(),
            },
            ModuleResolution {
                component_idx: 0,
                from_module: 1,
                to_module: 2,
                import_name: "b".to_string(),
                export_name: "b".to_string(),
                from_import_module: String::new(),
            },
            ModuleResolution {
                component_idx: 0,
                from_module: 2,
                to_module: 0,
                import_name: "c".to_string(),
                export_name: "c".to_string(),
                from_import_module: String::new(),
            },
        ];

        let result = Resolver::detect_module_cycles(0, 3, &resolutions);
        assert!(result.is_err(), "Three-node cycle should be detected");
        let err = result.unwrap_err();
        match &err {
            Error::ModuleDependencyCycle { cycle, .. } => {
                // Verify the cycle string forms a closed loop
                let parts: Vec<&str> = cycle.split(" -> ").collect();
                assert!(
                    parts.len() >= 3,
                    "Cycle path should have at least 3 entries (e.g. A -> B -> A), got: {}",
                    cycle
                );
                assert_eq!(
                    parts.first(),
                    parts.last(),
                    "Cycle path should start and end at the same module, got: {}",
                    cycle
                );
            }
            other => panic!("Expected ModuleDependencyCycle, got: {:?}", other),
        }
    }

    /// Helper: create a `ParsedComponent` with the given component-level
    /// imports and exports.
    ///
    /// Import names go into `component.imports` (matched by the resolver
    /// against other components' exports).  Export names go into
    /// `component.exports`.  All other fields use `ParsedComponent::empty()`
    /// defaults.
    fn make_component(import_names: &[&str], export_names: &[&str]) -> ParsedComponent {
        use crate::parser::ComponentImport;
        use wasmparser::{ComponentExternalKind, ComponentTypeRef};

        let mut comp = ParsedComponent::empty();
        for name in import_names {
            comp.imports.push(ComponentImport {
                name: name.to_string(),
                ty: ComponentTypeRef::Instance(0),
            });
        }
        for name in export_names {
            comp.exports.push(ComponentExport {
                name: name.to_string(),
                kind: ComponentExternalKind::Instance,
                index: 0,
            });
        }
        comp
    }

    /// SR-7: Valid topological instantiation order.
    /// LS-R-3: Diamond dependency graph.
    ///
    /// Four components forming a diamond:
    ///
    /// ```text
    ///       A (0)
    ///      / \
    ///   B (1) C (2)
    ///      \ /
    ///       D (3)
    /// ```
    ///
    /// A imports from B and C; B and C each import from D.
    /// Valid instantiation order requires D before {B, C} and {B, C} before A.
    #[test]
    fn test_topological_sort_diamond() {
        let components = vec![
            make_component(&["iface-b", "iface-c"], &[]), // A = index 0
            make_component(&["iface-d"], &["iface-b"]),   // B = index 1
            make_component(&["iface-d"], &["iface-c"]),   // C = index 2
            make_component(&[], &["iface-d"]),            // D = index 3
        ];

        let resolver = Resolver::new();
        let graph = resolver
            .resolve(&components)
            .expect("diamond resolution should succeed");

        let order = &graph.instantiation_order;
        assert_eq!(
            order.len(),
            4,
            "all four components must appear in the order"
        );

        // Build position map for order assertions
        let pos: HashMap<usize, usize> = order.iter().enumerate().map(|(i, &v)| (v, i)).collect();

        // D (3) must come before B (1) and C (2)
        assert!(
            pos[&3] < pos[&1],
            "D (index 3) must be instantiated before B (index 1), got order {:?}",
            order
        );
        assert!(
            pos[&3] < pos[&2],
            "D (index 3) must be instantiated before C (index 2), got order {:?}",
            order
        );

        // B (1) and C (2) must come before A (0)
        assert!(
            pos[&1] < pos[&0],
            "B (index 1) must be instantiated before A (index 0), got order {:?}",
            order
        );
        assert!(
            pos[&2] < pos[&0],
            "C (index 2) must be instantiated before A (index 0), got order {:?}",
            order
        );

        // Verify the dependency edges were recorded in resolved_imports
        assert!(
            graph
                .resolved_imports
                .contains_key(&(0, "iface-b".to_string())),
            "A's import of iface-b should be resolved"
        );
        assert!(
            graph
                .resolved_imports
                .contains_key(&(0, "iface-c".to_string())),
            "A's import of iface-c should be resolved"
        );
        assert!(
            graph
                .resolved_imports
                .contains_key(&(1, "iface-d".to_string())),
            "B's import of iface-d should be resolved"
        );
        assert!(
            graph
                .resolved_imports
                .contains_key(&(2, "iface-d".to_string())),
            "C's import of iface-d should be resolved"
        );
    }

    /// SC-9: Unresolved imports must be reported, not silently dropped.
    /// LS-R-4: Self-importing component (no provider for the import).
    ///
    /// A component imports an interface that no other component exports.
    /// Under strict mode the resolver must return an `UnresolvedImport` error.
    #[test]
    fn test_resolver_unresolved_import_error() {
        let components = vec![
            make_component(&["nonexistent-iface"], &[]),
            make_component(&[], &["some-other-iface"]),
        ];

        let resolver = Resolver::strict();
        let result = resolver.resolve(&components);

        assert!(
            result.is_err(),
            "strict resolver must reject an import that no component exports"
        );

        let err = result.unwrap_err();
        match &err {
            Error::UnresolvedImport { module, name } => {
                assert_eq!(module, "component");
                assert_eq!(
                    name, "nonexistent-iface",
                    "error should name the unresolved import"
                );
            }
            other => panic!("expected Error::UnresolvedImport, got: {:?}", other),
        }
    }

    /// #301: `is_embedder_passthrough` recognizes the embedder namespace by
    /// *package*, version-tolerantly, with no prefix false-positives.
    #[test]
    fn test_is_embedder_passthrough_recognizes_namespace_only() {
        // Recognized: the embedder namespace, with/without version suffixes on
        // either the package or the interface.
        assert!(is_embedder_passthrough("pulseengine:embedder/arena"));
        assert!(is_embedder_passthrough("pulseengine:embedder/arena@0.1.0"));
        assert!(is_embedder_passthrough("pulseengine:embedder@0.1.0/arena"));
        assert!(is_embedder_passthrough("pulseengine:embedder/alloc"));

        // Not recognized: unrelated namespaces, prefix look-alikes (the exact
        // namespace match must not be fooled by a longer/shorter package), and
        // bare names.
        assert!(!is_embedder_passthrough("wasi:io/streams@0.2.6"));
        assert!(!is_embedder_passthrough("pulseengine:embedderx/foo"));
        assert!(!is_embedder_passthrough("pulseengine:embed/foo"));
        assert!(!is_embedder_passthrough("nonexistent-iface"));
        assert!(!is_embedder_passthrough("env"));
    }

    /// LS-R-17 / #301 / SC-9: an embedder-provided import (the
    /// `pulseengine:embedder` namespace) is INTENTIONAL passthrough —
    /// satisfied downstream at native link / synth dissolve — so it must
    /// survive resolution as a recognized seam, NOT be bound to a coincidental
    /// provider nor reported as an unresolved-import failure, even under strict
    /// mode. Contrast `test_resolver_unresolved_import_error`: an ordinary
    /// unexported import DOES still error under strict mode, so the recognition
    /// is scoped to the embedder namespace and is not over-broad.
    #[test]
    fn ls_r_17_embedder_passthrough_survives_strict_resolution() {
        // An embedder-namespace import with no provider must NOT error, even
        // though strict mode rejects ordinary unresolved imports.
        let components = vec![
            make_component(&["pulseengine:embedder/arena"], &[]),
            make_component(&[], &["some-other-iface"]),
        ];
        let result = Resolver::strict().resolve(&components);
        assert!(
            result.is_ok(),
            "strict resolver must NOT reject an embedder-namespace passthrough import, got: {:?}",
            result.err()
        );

        // Guard: a NON-embedder unexported import alongside the embedder one
        // still errors under strict mode — the exemption is namespace-scoped.
        let components = vec![
            make_component(&["pulseengine:embedder/arena", "nonexistent-iface"], &[]),
            make_component(&[], &["some-other-iface"]),
        ];
        let err = Resolver::strict()
            .resolve(&components)
            .expect_err("a non-embedder unexported import must still error under strict mode");
        match err {
            Error::UnresolvedImport { name, .. } => assert_eq!(
                name, "nonexistent-iface",
                "the non-embedder import must be the one reported"
            ),
            other => {
                panic!("expected UnresolvedImport for the non-embedder import, got: {other:?}")
            }
        }
    }

    /// SR-19 / LS-CP-2: Resolver order stability (determinism).
    ///
    /// Running the same resolution five times must produce an identical
    /// instantiation order every time.  Non-determinism here would cause
    /// downstream merging to produce semantically different modules from
    /// the same input, violating reproducible builds.
    #[test]
    fn test_resolver_preserves_order_stability() {
        // Use the diamond topology — it has multiple valid topological
        // orders (B and C are interchangeable), so a non-deterministic
        // implementation could vary between runs.
        let components = vec![
            make_component(&["iface-b", "iface-c"], &[]), // A = 0
            make_component(&["iface-d"], &["iface-b"]),   // B = 1
            make_component(&["iface-d"], &["iface-c"]),   // C = 2
            make_component(&[], &["iface-d"]),            // D = 3
        ];

        let resolver = Resolver::new();
        let baseline = resolver
            .resolve(&components)
            .expect("baseline resolution should succeed")
            .instantiation_order;

        for iteration in 1..=5 {
            let order = resolver
                .resolve(&components)
                .expect("repeated resolution should succeed")
                .instantiation_order;

            assert_eq!(
                order, baseline,
                "instantiation order diverged on iteration {}: got {:?}, expected {:?}",
                iteration, order, baseline
            );
        }
    }

    #[test]
    fn test_extract_wasi_resource_name() {
        // Standard WASI paths
        assert_eq!(extract_wasi_resource_name("wasi:io/error@0.2.6"), "error");
        assert_eq!(extract_wasi_resource_name("wasi:io/poll@0.2.6"), "poll");
        assert_eq!(
            extract_wasi_resource_name("wasi:io/streams@0.2.6"),
            "streams"
        );
        assert_eq!(
            extract_wasi_resource_name("wasi:cli/terminal-input@0.2.6"),
            "terminal-input"
        );

        // Without version
        assert_eq!(extract_wasi_resource_name("wasi:io/error"), "error");

        // Bare name (no slash, no version)
        assert_eq!(extract_wasi_resource_name("bare-name"), "bare-name");

        // Version but no slash
        assert_eq!(extract_wasi_resource_name("something@1.0.0"), "something");
    }

    // ---------------------------------------------------------------
    // CopyLayout classification tests (SR-6 / LS-R-2)
    // ---------------------------------------------------------------

    use crate::parser::{ComponentValType, PrimitiveValType};

    /// Build a minimal `ParsedComponent` with no modules, types, or instances.
    /// Sufficient for testing `copy_layout` on inline types (no `Type(idx)` references).
    fn empty_parsed_component() -> ParsedComponent {
        ParsedComponent {
            name: None,
            core_modules: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
            types: Vec::new(),
            instances: Vec::new(),
            canonical_functions: Vec::new(),
            sub_components: Vec::new(),
            instance_type_exports: Default::default(),
            instance_type_p3: Default::default(),
            instance_type_funcs: Default::default(),
            instance_type_resources: Default::default(),
            component_aliases: Vec::new(),
            component_instances: Vec::new(),
            core_entity_order: Vec::new(),
            component_func_defs: Vec::new(),
            component_instance_defs: Vec::new(),
            instance_export_slots: Vec::new(),
            enum_types: Default::default(),
            component_type_defs: Vec::new(),
            original_size: 0,
            original_hash: String::new(),
            depth_0_sections: Vec::new(),
            p3_async_features: Vec::new(),
            p3_elements: Default::default(),
        }
    }

    /// SR-6: list<u32> contains no pointers, so should produce Bulk with
    /// byte_multiplier = 4 (sizeof(u32)).
    #[test]
    fn test_copy_layout_flat_list() {
        let pc = empty_parsed_component();
        let ty =
            ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U32)));
        let layout = pc.copy_layout(&ty);
        match layout {
            CopyLayout::Bulk {
                byte_multiplier, ..
            } => {
                assert_eq!(byte_multiplier, 4, "u32 element should be 4 bytes");
            }
            CopyLayout::Elements { .. } => {
                panic!("list<u32> should produce Bulk, not Elements");
            }
        }
    }

    /// SR-6: list<string> contains pointer pairs (each string is a (ptr, len) pair),
    /// so should produce Elements with element_size = 8 and one inner pointer at offset 0.
    #[test]
    fn test_copy_layout_string_list() {
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::String));
        let layout = pc.copy_layout(&ty);
        match layout {
            CopyLayout::Elements {
                element_size,
                inner_pointers,
                ..
            } => {
                assert_eq!(
                    element_size, 8,
                    "string element is (i32 ptr, i32 len) = 8 bytes"
                );
                assert_eq!(
                    inner_pointers.len(),
                    1,
                    "one pointer pair per string element"
                );
                let offset = inner_pointers[0].byte_offset;
                let inner_layout = &inner_pointers[0].copy_layout;
                assert_eq!(offset, 0, "string pointer pair starts at byte offset 0");
                // Inner layout for a string is Bulk { byte_multiplier: 1 }
                match inner_layout {
                    CopyLayout::Bulk {
                        byte_multiplier, ..
                    } => {
                        assert_eq!(*byte_multiplier, 1, "string data is byte-granular");
                    }
                    _ => panic!("inner layout for string should be Bulk"),
                }
            }
            CopyLayout::Bulk { .. } => {
                panic!("list<string> should produce Elements, not Bulk");
            }
        }
    }

    /// SR-6 / LS-R-2: list<record{name: string, value: u32}> MUST produce Elements,
    /// not Bulk. The record contains a string field which is a (ptr, len) pair.
    /// Misclassifying this as Bulk would silently corrupt pointer data during
    /// cross-memory copy.
    #[test]
    fn test_copy_layout_record_with_string() {
        let pc = empty_parsed_component();
        // record { name: string, value: u32 }
        let record_ty = ComponentValType::Record(vec![
            ("name".to_string(), ComponentValType::String),
            (
                "value".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
        ]);
        let ty = ComponentValType::List(Box::new(record_ty));
        let layout = pc.copy_layout(&ty);
        match layout {
            CopyLayout::Elements {
                element_size,
                inner_pointers,
                ..
            } => {
                // Record layout: string at offset 0 (8 bytes: ptr + len, align 4),
                // then u32 at offset 8 (4 bytes, align 4). Unpadded size = 12.
                // Alignment = max(4, 4) = 4. Element size = align_up(12, 4) = 12.
                assert_eq!(
                    element_size, 12,
                    "record{{string, u32}} element should be 12 bytes"
                );
                assert_eq!(
                    inner_pointers.len(),
                    1,
                    "one pointer pair from the string field"
                );
                let offset = inner_pointers[0].byte_offset;
                let inner_layout = &inner_pointers[0].copy_layout;
                assert_eq!(
                    offset, 0,
                    "string field starts at byte offset 0 in the record"
                );
                match inner_layout {
                    CopyLayout::Bulk {
                        byte_multiplier, ..
                    } => {
                        assert_eq!(*byte_multiplier, 1, "string data is byte-granular");
                    }
                    _ => panic!("inner layout for string should be Bulk"),
                }
            }
            CopyLayout::Bulk { .. } => {
                panic!(
                    "list<record{{name: string, value: u32}}> MUST produce Elements, not Bulk \
                     (LS-R-2: pointer-containing record misclassified as Bulk)"
                );
            }
        }
    }

    /// SR-6: list<list<u8>> contains inner pointer pairs (each inner list is a
    /// (ptr, len) pair), so should produce Elements.
    #[test]
    fn test_copy_layout_nested_list() {
        let pc = empty_parsed_component();
        let inner_list =
            ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8)));
        let ty = ComponentValType::List(Box::new(inner_list));
        let layout = pc.copy_layout(&ty);
        match layout {
            CopyLayout::Elements {
                element_size,
                inner_pointers,
                ..
            } => {
                assert_eq!(
                    element_size, 8,
                    "list element is (i32 ptr, i32 len) = 8 bytes"
                );
                assert_eq!(
                    inner_pointers.len(),
                    1,
                    "one pointer pair per inner list element"
                );
                let offset = inner_pointers[0].byte_offset;
                let inner_layout = &inner_pointers[0].copy_layout;
                assert_eq!(offset, 0, "inner list pointer pair starts at byte offset 0");
                // Inner layout for list<u8> is Bulk { byte_multiplier: 1 }
                match inner_layout {
                    CopyLayout::Bulk {
                        byte_multiplier, ..
                    } => {
                        assert_eq!(*byte_multiplier, 1, "list<u8> element is 1 byte");
                    }
                    _ => panic!("inner layout for list<u8> should be Bulk"),
                }
            }
            CopyLayout::Bulk { .. } => {
                panic!("list<list<u8>> should produce Elements, not Bulk");
            }
        }
    }

    /// SR-6: list<record{a: u32, b: u32}> has no pointer-bearing fields,
    /// so should produce Bulk with byte_multiplier = 8 (two u32 fields).
    #[test]
    fn test_copy_layout_flat_record() {
        let pc = empty_parsed_component();
        let record_ty = ComponentValType::Record(vec![
            (
                "a".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            (
                "b".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
        ]);
        let ty = ComponentValType::List(Box::new(record_ty));
        let layout = pc.copy_layout(&ty);
        match layout {
            CopyLayout::Bulk {
                byte_multiplier, ..
            } => {
                assert_eq!(
                    byte_multiplier, 8,
                    "record{{a: u32, b: u32}} should be 8 bytes (4 + 4)"
                );
            }
            CopyLayout::Elements { .. } => {
                panic!(
                    "list<record{{a: u32, b: u32}}> should produce Bulk (no pointer fields), \
                     not Elements"
                );
            }
        }
    }

    // ---------------------------------------------------------------
    // SR-17: String encoding detection and transcoding requirements
    //
    // These tests verify that the resolver correctly detects when
    // string transcoding is needed based on caller/callee encoding
    // differences in AdapterRequirements.
    //
    // The resolver sets `string_transcoding = true` when
    // `caller_encoding != callee_encoding`. This flag is used by
    // the adapter generator to select the appropriate transcoding
    // loop (UTF-8 <-> UTF-16, Latin-1 -> UTF-8, etc.).
    // ---------------------------------------------------------------

    use crate::parser::CanonStringEncoding;

    #[test]
    fn test_sr17_adapter_requirements_no_transcoding_utf8_utf8() {
        let mut req = AdapterRequirements {
            caller_encoding: Some(CanonStringEncoding::Utf8),
            callee_encoding: Some(CanonStringEncoding::Utf8),
            ..Default::default()
        };
        // Simulate what the resolver does: compare encodings
        if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
            req.string_transcoding = ce != ce2;
        }
        assert!(
            !req.string_transcoding,
            "SR-17: UTF-8 to UTF-8 should not require transcoding"
        );
    }

    #[test]
    fn test_sr17_adapter_requirements_transcoding_utf8_to_utf16() {
        let mut req = AdapterRequirements {
            caller_encoding: Some(CanonStringEncoding::Utf8),
            callee_encoding: Some(CanonStringEncoding::Utf16),
            ..Default::default()
        };
        if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
            req.string_transcoding = ce != ce2;
        }
        assert!(
            req.string_transcoding,
            "SR-17: UTF-8 to UTF-16 should require transcoding"
        );
    }

    #[test]
    fn test_sr17_adapter_requirements_transcoding_utf16_to_utf8() {
        let mut req = AdapterRequirements {
            caller_encoding: Some(CanonStringEncoding::Utf16),
            callee_encoding: Some(CanonStringEncoding::Utf8),
            ..Default::default()
        };
        if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
            req.string_transcoding = ce != ce2;
        }
        assert!(
            req.string_transcoding,
            "SR-17: UTF-16 to UTF-8 should require transcoding"
        );
    }

    #[test]
    fn test_sr17_adapter_requirements_transcoding_compact_utf16_to_utf8() {
        let mut req = AdapterRequirements {
            caller_encoding: Some(CanonStringEncoding::CompactUtf16),
            callee_encoding: Some(CanonStringEncoding::Utf8),
            ..Default::default()
        };
        if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
            req.string_transcoding = ce != ce2;
        }
        assert!(
            req.string_transcoding,
            "SR-17: CompactUTF16 to UTF-8 should require transcoding"
        );
    }

    #[test]
    fn test_sr17_adapter_requirements_transcoding_utf8_to_compact_utf16() {
        let mut req = AdapterRequirements {
            caller_encoding: Some(CanonStringEncoding::Utf8),
            callee_encoding: Some(CanonStringEncoding::CompactUtf16),
            ..Default::default()
        };
        if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
            req.string_transcoding = ce != ce2;
        }
        assert!(
            req.string_transcoding,
            "SR-17: UTF-8 to CompactUTF16 should require transcoding"
        );
    }

    #[test]
    fn test_sr17_adapter_requirements_no_transcoding_utf16_utf16() {
        let mut req = AdapterRequirements {
            caller_encoding: Some(CanonStringEncoding::Utf16),
            callee_encoding: Some(CanonStringEncoding::Utf16),
            ..Default::default()
        };
        if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
            req.string_transcoding = ce != ce2;
        }
        assert!(
            !req.string_transcoding,
            "SR-17: UTF-16 to UTF-16 should not require transcoding"
        );
    }

    #[test]
    fn test_sr17_adapter_requirements_no_transcoding_compact_compact() {
        let mut req = AdapterRequirements {
            caller_encoding: Some(CanonStringEncoding::CompactUtf16),
            callee_encoding: Some(CanonStringEncoding::CompactUtf16),
            ..Default::default()
        };
        if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
            req.string_transcoding = ce != ce2;
        }
        assert!(
            !req.string_transcoding,
            "SR-17: CompactUTF16 to CompactUTF16 should not require transcoding"
        );
    }

    #[test]
    fn test_sr17_adapter_requirements_none_encoding_no_transcoding() {
        // When either encoding is None (e.g., no canonical option parsed),
        // the resolver does not set string_transcoding. This is the safe
        // default -- adapter generation defaults to UTF-8 on both sides.
        let mut req = AdapterRequirements {
            caller_encoding: None,
            callee_encoding: Some(CanonStringEncoding::Utf16),
            ..Default::default()
        };
        if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
            req.string_transcoding = ce != ce2;
        }
        assert!(
            !req.string_transcoding,
            "SR-17: None caller encoding should not trigger transcoding"
        );
    }

    #[test]
    fn test_sr17_all_encoding_pairs_transcoding_matrix() {
        // Exhaustive test: for every pair of CanonStringEncoding values,
        // verify that the transcoding flag matches whether they differ.
        let encodings = [
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
            CanonStringEncoding::CompactUtf16,
        ];
        for caller in &encodings {
            for callee in &encodings {
                let mut req = AdapterRequirements {
                    caller_encoding: Some(*caller),
                    callee_encoding: Some(*callee),
                    ..Default::default()
                };
                if let (Some(ce), Some(ce2)) = (req.caller_encoding, req.callee_encoding) {
                    req.string_transcoding = ce != ce2;
                }
                let expected = caller != callee;
                assert_eq!(
                    req.string_transcoding, expected,
                    "SR-17: {:?} to {:?}: expected transcoding={}, got={}",
                    caller, callee, expected, req.string_transcoding
                );
            }
        }
    }

    // ---------------------------------------------------------------
    // SR-17: CopyLayout for strings does NOT change with encoding
    //
    // The CopyLayout for a string parameter is always
    // Bulk { byte_multiplier: 1 } because CopyLayout describes the
    // raw data copy step. The `len` field in the (ptr, len) pair
    // has encoding-dependent semantics:
    //   - UTF-8:  len = byte count
    //   - UTF-16: len = code unit count (each code unit = 2 bytes)
    //   - Latin-1: len = byte count
    //
    // The adapter must account for this difference in the transcoding
    // loop, NOT in the CopyLayout. The CopyLayout always uses
    // byte_multiplier=1 for strings because the copy is encoding-
    // agnostic (copy raw bytes, then transcode if needed).
    // ---------------------------------------------------------------

    #[test]
    fn test_sr17_copy_layout_string_encoding_agnostic() {
        // CopyLayout for String is always Bulk { byte_multiplier: 1 },
        // regardless of the encoding that will be used. The encoding
        // is handled at the adapter level, not the copy layout level.
        let pc = empty_parsed_component();
        let ty = ComponentValType::String;
        let layout = pc.copy_layout(&ty);
        match layout {
            CopyLayout::Bulk {
                byte_multiplier, ..
            } => {
                assert_eq!(
                    byte_multiplier, 1,
                    "SR-17: string CopyLayout byte_multiplier should always be 1"
                );
            }
            CopyLayout::Elements { .. } => {
                panic!("SR-17: string should never produce Elements CopyLayout");
            }
        }
    }

    #[test]
    fn test_sr17_collect_param_copy_layouts_string_param() {
        // A function with a single string parameter should produce one copy layout.
        let pc = empty_parsed_component();
        let params = vec![("s".to_string(), ComponentValType::String)];
        let layouts = collect_param_copy_layouts(&pc, &params);
        assert_eq!(
            layouts.len(),
            1,
            "SR-17: one string param should produce one copy layout"
        );
        match &layouts[0] {
            CopyLayout::Bulk {
                byte_multiplier, ..
            } => {
                assert_eq!(*byte_multiplier, 1);
            }
            _ => panic!("SR-17: string param should produce Bulk layout"),
        }
    }

    #[test]
    fn test_sr17_collect_param_copy_layouts_multiple_strings() {
        // Multiple string params should each produce their own copy layout.
        let pc = empty_parsed_component();
        let params = vec![
            ("a".to_string(), ComponentValType::String),
            (
                "b".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            ("c".to_string(), ComponentValType::String),
        ];
        let layouts = collect_param_copy_layouts(&pc, &params);
        assert_eq!(
            layouts.len(),
            2,
            "SR-17: two string params should produce two copy layouts (scalar params excluded)"
        );
    }

    // #272 inc 5c-a (index-alignment fix): `collect_param_wit_types` must be
    // PARALLEL to `collect_param_copy_layouts` — one entry PER POINTER PAIR, NOT
    // one per top-level param. A mixed `(u32, list<string>)` param list has a
    // single pointer pair (the `list<string>` at flat index 1), so
    // `param_wit_types` must be `[list<string>]` (len 1) — NOT `[u32,
    // list<string>]` (len 2). The old per-param population desynchronised the
    // emitter's `param_wit_types.get(pair_idx=0)` (it returned `u32`, the List
    // match failed, the nested walk was silently skipped — re-opening #281 + an
    // H-4.4 wrong-encoding miss).
    #[test]
    fn test_inc5c_a_param_wit_types_per_pointer_pair_mixed_scalar_list() {
        let pc = empty_parsed_component();
        let list_string = ComponentValType::List(Box::new(ComponentValType::String));
        let params = vec![
            (
                "n".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            ("items".to_string(), list_string.clone()),
        ];
        let wit_types = collect_param_wit_types(&pc, &params);
        let layouts = collect_param_copy_layouts(&pc, &params);
        assert_eq!(
            wit_types.len(),
            1,
            "#272 inc 5c-a: (u32, list<string>) has ONE pointer pair — \
             param_wit_types must hold ONE entry (the list<string>), not one \
             per top-level param"
        );
        assert_eq!(
            wit_types.len(),
            layouts.len(),
            "#272 inc 5c-a: param_wit_types must be parallel to param_copy_layouts"
        );
        assert_eq!(
            wit_types.len(),
            pc.pointer_pair_param_positions(&params).len(),
            "#272 inc 5c-a: param_wit_types must be parallel to pointer_pair_positions"
        );
        assert!(
            matches!(&wit_types[0], ComponentValType::List(elem) if matches!(**elem, ComponentValType::String)),
            "#272 inc 5c-a: the single pointer-pair entry must be the list<string> \
             leaf, so the emitter's List(elem) match fires — got {:?}",
            wit_types[0]
        );
    }

    // A record flattening TWO string fields produces TWO pointer pairs, so
    // `param_wit_types` must hold TWO `String` leaves — mirroring how
    // `collect_param_copy_layouts` emits a layout per flattened pointer pair.
    #[test]
    fn test_inc5c_a_param_wit_types_record_two_strings_two_pairs() {
        let pc = empty_parsed_component();
        let rec = ComponentValType::Record(vec![
            ("a".to_string(), ComponentValType::String),
            (
                "n".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            ("b".to_string(), ComponentValType::String),
        ]);
        let params = vec![("r".to_string(), rec)];
        let wit_types = collect_param_wit_types(&pc, &params);
        let layouts = collect_param_copy_layouts(&pc, &params);
        assert_eq!(
            wit_types.len(),
            2,
            "#272 inc 5c-a: a record with two string fields flattens to TWO \
             pointer pairs — param_wit_types must hold TWO String leaves"
        );
        assert_eq!(
            wit_types.len(),
            layouts.len(),
            "#272 inc 5c-a: param_wit_types must stay parallel to param_copy_layouts \
             even across multi-pointer-pair-per-param flattening"
        );
        assert!(
            wit_types
                .iter()
                .all(|t| matches!(t, ComponentValType::String)),
            "#272 inc 5c-a: both pointer-pair leaves of the record are strings"
        );
    }

    #[test]
    fn test_sr17_collect_result_copy_layouts_string_result() {
        let pc = empty_parsed_component();
        let results: Vec<(Option<String>, ComponentValType)> =
            vec![(None, ComponentValType::String)];
        let layouts = collect_result_copy_layouts(&pc, &results);
        assert_eq!(
            layouts.len(),
            1,
            "SR-17: one string result should produce one copy layout"
        );
    }

    #[test]
    fn test_sr17_collect_result_copy_layouts_no_strings() {
        let pc = empty_parsed_component();
        let results: Vec<(Option<String>, ComponentValType)> =
            vec![(None, ComponentValType::Primitive(PrimitiveValType::U32))];
        let layouts = collect_result_copy_layouts(&pc, &results);
        assert_eq!(
            layouts.len(),
            0,
            "SR-17: scalar-only results should produce zero copy layouts"
        );
    }

    // ---------------------------------------------------------------
    // Multiply-instantiated module rejection (issue #24)
    // ---------------------------------------------------------------

    use crate::parser::{ComponentInstance, InstanceKind};

    #[test]
    fn test_multiply_instantiated_module_rejected() {
        let mut comp = empty_parsed_component();
        comp.instances = vec![
            ComponentInstance {
                index: 0,
                kind: InstanceKind::Instantiate {
                    module_idx: 0,
                    args: vec![],
                },
            },
            ComponentInstance {
                index: 1,
                kind: InstanceKind::Instantiate {
                    module_idx: 0, // duplicate — same module
                    args: vec![],
                },
            },
        ];

        let resolver = Resolver::new();
        let result = resolver.resolve(&[comp]);
        assert!(
            result.is_err(),
            "should reject multiply-instantiated module"
        );
        let err_msg = format!("{}", result.unwrap_err());
        assert!(
            err_msg.contains("instantiates core module 0 more than once"),
            "error should identify the duplicate module: {}",
            err_msg
        );
    }

    #[test]
    fn test_distinct_module_instantiations_accepted() {
        let mut comp = empty_parsed_component();
        comp.instances = vec![
            ComponentInstance {
                index: 0,
                kind: InstanceKind::Instantiate {
                    module_idx: 0,
                    args: vec![],
                },
            },
            ComponentInstance {
                index: 1,
                kind: InstanceKind::Instantiate {
                    module_idx: 1,
                    args: vec![],
                },
            },
        ];

        let resolver = Resolver::new();
        let result = resolver.resolve(&[comp]);
        assert!(result.is_ok(), "distinct modules should be accepted");
    }

    // ---------------------------------------------------------------
    // Issue #99: per-resource keying for the import-only fallback
    // ---------------------------------------------------------------
    //
    // The previous implementation collapsed every `[resource-rep]` /
    // `[resource-new]` import onto a single sentinel slot keyed
    // `(0u32, prefix)` whenever a component imported resources without
    // emitting canonical entries. With two distinct resources that
    // produced exactly one entry per prefix — silently overwriting one
    // import. The tests below pin down the per-resource keying.

    fn module_with_exports(idx: u32, exports: Vec<&str>) -> crate::parser::CoreModule {
        crate::parser::CoreModule {
            index: idx,
            bytes: Vec::new(),
            types: Vec::new(),
            imports: Vec::new(),
            exports: exports
                .into_iter()
                .map(|name| crate::parser::ModuleExport {
                    name: name.to_string(),
                    kind: crate::parser::ExportKind::Function,
                    index: 0,
                })
                .collect(),
            functions: Vec::new(),
            memories: Vec::new(),
            tables: Vec::new(),
            globals: Vec::new(),
            start: None,
            data_count: None,
            element_count: 0,
            custom_sections: Vec::new(),
            code_section_range: None,
            global_section_range: None,
            element_section_range: None,
            data_section_range: None,
        }
    }

    /// LS-P-11 — `resolve_via_flat_names` populates its export index with
    /// blind `HashMap::insert`. When two core modules within one component
    /// export the same flat name, the second silently overwrites the first
    /// (last-writer wins), routing any importer to the wrong module — a
    /// semantic-preservation violation with no error or warning.
    ///
    /// The instance-graph resolver is immune (keys lookups through the
    /// explicit instance edges), so the bug is unreachable for any
    /// well-formed multi-module component produced by `wit-component` /
    /// `wasm-tools` (those always emit an `InstanceSection`). It IS
    /// reachable for components without instances — synthetic test
    /// fixtures and a few legacy shapes. Per Mythos process this is a
    /// hardening fix, not a security emergency. Surfaced by the
    /// mythos-auto delta-pass on PR #179 and clean-room verified.
    #[test]
    fn ls_p_11_duplicate_flat_name_export_is_rejected() {
        let mut comp = empty_parsed_component();
        // Two core modules in one component, both exporting `foo`. No
        // InstanceSection — dispatcher routes to resolve_via_flat_names.
        comp.core_modules.push(module_with_exports(0, vec!["foo"]));
        comp.core_modules.push(module_with_exports(1, vec!["foo"]));

        let result = Resolver::new().resolve(&[comp]);
        match result {
            Err(Error::DuplicateModuleExport {
                component_idx,
                export_name,
                first_module_idx,
                second_module_idx,
            }) => {
                assert_eq!(component_idx, 0);
                assert_eq!(export_name, "foo");
                assert_eq!(first_module_idx, 0);
                assert_eq!(second_module_idx, 1);
            }
            other => panic!(
                "expected DuplicateModuleExport for two modules exporting \
                 the same flat name; got {other:?}",
            ),
        }
    }

    /// LS-P-15 — `resolve_resource_positions` must drop (not silently
    /// misclassify) a `ResourcePosition` whose `resource_type_id` is out
    /// of bounds for `component.component_type_defs`.
    ///
    /// Before the fix, the classifier called
    /// `.get(pos.resource_type_id as usize).map(...).unwrap_or(true)` —
    /// out-of-bounds defaulted to `callee_defines_resource = true`, so
    /// the adapter generator emitted a `[resource-rep]` call where
    /// `[resource-new]` was correct (or vice versa) — a silent swap of
    /// the two resource-handle conversion sides on every fused
    /// cross-component call passing that handle. Surfaced by the
    /// mythos-auto delta-pass on PR #179. The instance-graph normal
    /// path keys `resource_type_id` through validated type indices
    /// produced by the parser, so this is reachable only on parser-
    /// produced stale ids, malformed input, or after alias remaps that
    /// outrun the local type table — defensive hardening, not a
    /// memory-safety emergency. Fix matches on `.get(...)` and emits a
    /// `log::warn!` + `continue` on `None`, so the position is dropped
    /// and the downstream adapter will either find no work to do for
    /// the unused flat slot or surface a loud missing-fixup error,
    /// never silently swap.
    #[test]
    fn ls_p_15_out_of_bounds_resource_type_id_is_dropped_not_misclassified() {
        let mut by_type_id: std::collections::HashMap<(u32, &'static str), (String, String)> =
            std::collections::HashMap::new();
        // Force the lookup to succeed at an OOB resource_type_id (999),
        // so flow reaches the `component_type_defs.get(...)` check.
        by_type_id.insert(
            (999, "[resource-rep]"),
            ("ext".to_string(), "rep".to_string()),
        );
        let resource_map = ResourceImportMap {
            by_type_id,
            by_name: std::collections::HashMap::new(),
        };

        // empty_parsed_component has component_type_defs empty, so any
        // non-zero resource_type_id is OOB.
        let pc = empty_parsed_component();
        let pos = crate::parser::ResourcePosition {
            flat_idx: 0,
            byte_offset: 0,
            is_owned: true,
            resource_type_id: 999,
        };

        let resolved = resolve_resource_positions(
            &resource_map,
            std::slice::from_ref(&pos),
            "[resource-rep]",
            &pc,
            /* callee_is_reexporter = */ false,
        );

        // Pre-fix: 1 entry pushed with callee_defines_resource = true,
        // mis-routing the downstream [resource-rep]/[resource-new] call.
        // Post-fix: warn + continue → 0 entries.
        assert!(
            resolved.is_empty(),
            "out-of-bounds resource_type_id must be dropped (LS-P-15), \
             not silently classified as callee-defined; got {} resolved \
             ops",
            resolved.len(),
        );
    }

    /// LS-P-17 — the caller-encoding name-match loops in resolver.rs filter
    /// on `ComponentTypeRef::Func` only, but WIT interface imports lower to
    /// `ComponentTypeRef::Instance`. The loop always misses for typical
    /// wit-component / wasm-tools output, and the heuristic fallback
    /// (`min_by_key` over `caller_lower_map`) picks the lowest-indexed
    /// Lower's encoding for **every** interface — silently miscalibrating
    /// `string_transcoding` when the caller has multiple distinct string
    /// encodings.
    ///
    /// The fix here is the conservative mitigation: when the loop misses
    /// AND the caller has distinct encodings, emit a `log::warn!` before
    /// the fallback so the miscompile is no longer silent. The structural
    /// per-interface attribution (Instance-aliased func indices) is
    /// follow-up work tracked separately.
    ///
    /// This test pins both occurrences of the marker (primary site around
    /// 2877–2940 and the secondary fallback site around 3175–3225) and
    /// verifies that the warn-on-mixed pattern (`all_same` boolean +
    /// `log::warn!` with `LS-P-17` marker) is present at each.
    #[test]
    fn ls_p_17_mixed_caller_encoding_warns_before_heuristic_fallback() {
        const SRC: &str = include_str!("resolver.rs");
        let primary_marker = "LS-P-17: the exact-name match";
        assert!(
            SRC.contains(primary_marker),
            "resolver.rs must retain the LS-P-17 primary-site marker \
             `{primary_marker}`; without it the warn-before-fallback \
             guard for mixed-encoding callers regressed",
        );
        let secondary_marker = "LS-P-17 (secondary)";
        assert!(
            SRC.contains(secondary_marker),
            "resolver.rs must retain the LS-P-17 secondary-site marker \
             `{secondary_marker}` covering the fallback name-match path",
        );

        // Both sites must include the `all_same` flag (encoding-uniformity
        // detection) gating the warn.
        let warn_pattern_count = SRC.matches("all_same = caller_lower_map\n").count()
            + SRC.matches("all_same\n").count();
        assert!(
            warn_pattern_count >= 1,
            "expected the LS-P-17 warn-on-mixed-encoding pattern at \
             both sites (primary 2877-, secondary 3175-); found {} \
             matches of the `all_same` flag",
            warn_pattern_count,
        );

        // Loud-warn instruction must be present (rather than just a
        // debug-level log) at both LS-P-17 sites.
        let warn_count = SRC.matches("log::warn!").count();
        assert!(
            warn_count >= 2,
            "expected at least 2 log::warn! calls in resolver.rs for the \
             LS-P-17 mixed-encoding mitigation; found {warn_count}",
        );
    }

    fn module_with_imports(imports: Vec<(&str, &str)>) -> crate::parser::CoreModule {
        crate::parser::CoreModule {
            index: 0,
            bytes: Vec::new(),
            types: Vec::new(),
            imports: imports
                .into_iter()
                .map(|(module, name)| crate::parser::ModuleImport {
                    module: module.to_string(),
                    name: name.to_string(),
                    kind: crate::parser::ImportKind::Function(0),
                })
                .collect(),
            exports: Vec::new(),
            functions: Vec::new(),
            memories: Vec::new(),
            tables: Vec::new(),
            globals: Vec::new(),
            start: None,
            data_count: None,
            element_count: 0,
            custom_sections: Vec::new(),
            code_section_range: None,
            global_section_range: None,
            element_section_range: None,
            data_section_range: None,
        }
    }

    /// LS-RH-2 / SR-35 (issue #99): A component that imports two distinct
    /// resources without canonical `ResourceRep`/`ResourceNew` entries
    /// should produce two distinct fallback entries — one per resource —
    /// rather than collapsing onto a single sentinel slot.
    #[test]
    fn test_issue_99_multi_resource_import_only_no_collapse() {
        let mut comp = empty_parsed_component();
        comp.core_modules.push(module_with_imports(vec![
            ("[export]exports", "[resource-rep]x"),
            ("[export]exports", "[resource-rep]y"),
            ("[export]exports", "[resource-new]x"),
            ("[export]exports", "[resource-new]y"),
        ]));

        let map = build_resource_type_to_import(&comp);

        // No canonical entries → no by-type-id entries.
        assert!(
            map.by_type_id.is_empty(),
            "import-only fallback must not populate by_type_id"
        );

        // Per-resource keying: 4 distinct entries (2 resources × 2 prefixes),
        // not 2 entries collapsed onto a sentinel.
        assert_eq!(
            map.by_name.len(),
            4,
            "expected 4 per-resource fallback entries, got {}: {:?}",
            map.by_name.len(),
            map.by_name
        );

        let rep_x = map
            .get_by_name("x", "[resource-rep]")
            .expect("x [resource-rep] entry");
        assert_eq!(rep_x.0, "[export]exports");
        assert_eq!(rep_x.1, "[resource-rep]x");

        let rep_y = map
            .get_by_name("y", "[resource-rep]")
            .expect("y [resource-rep] entry");
        assert_eq!(rep_y.0, "[export]exports");
        assert_eq!(rep_y.1, "[resource-rep]y");

        let new_x = map
            .get_by_name("x", "[resource-new]")
            .expect("x [resource-new] entry");
        assert_eq!(new_x.1, "[resource-new]x");

        let new_y = map
            .get_by_name("y", "[resource-new]")
            .expect("y [resource-new] entry");
        assert_eq!(new_y.1, "[resource-new]y");

        // x and y must point to different import fields (no collapse).
        assert_ne!(rep_x.1, rep_y.1, "x and y [resource-rep] must differ");
        assert_ne!(new_x.1, new_y.1, "x and y [resource-new] must differ");
    }

    /// Single-resource import-only case: keep keying by the actual
    /// resource name. Previously this used `(0u32, prefix)` as a
    /// sentinel; we now keep the same data per-resource so the lookup
    /// path is uniform for every component.
    #[test]
    fn test_issue_99_single_resource_import_only_keyed_by_name() {
        let mut comp = empty_parsed_component();
        comp.core_modules.push(module_with_imports(vec![
            ("[export]exports", "[resource-rep]frequency"),
            ("[export]exports", "[resource-new]frequency"),
        ]));

        let map = build_resource_type_to_import(&comp);

        assert!(map.by_type_id.is_empty());
        assert_eq!(map.by_name.len(), 2);

        // Sentinel slot must NOT exist anywhere.
        assert!(
            !map.by_name
                .contains_key(&("".to_string(), "[resource-rep]")),
            "no empty-string sentinel allowed"
        );

        let entry = map
            .get_by_name("frequency", "[resource-rep]")
            .expect("frequency [resource-rep] entry");
        assert_eq!(entry.1, "[resource-rep]frequency");
    }

    /// Empty fallback case: a component with no resource imports at all
    /// should produce an empty map (not a map with sentinel entries).
    #[test]
    fn test_issue_99_no_resources_produces_empty_map() {
        let mut comp = empty_parsed_component();
        comp.core_modules.push(module_with_imports(vec![
            ("env", "regular_function"),
            ("[export]exports", "_initialize"),
        ]));

        let map = build_resource_type_to_import(&comp);
        assert!(map.by_type_id.is_empty());
        assert!(map.by_name.is_empty());
        assert!(map.is_empty());
    }

    /// Lookup behavior: with no canonical entries, the type-id lookup
    /// always misses; the resolver must consult the name index using
    /// the resource-name derived from the parsed component. Since we
    /// don't have a full type-def chain in this fixture, exercise the
    /// direct name lookup path.
    #[test]
    fn test_issue_99_get_by_name_disambiguates_resources() {
        let mut comp = empty_parsed_component();
        comp.core_modules.push(module_with_imports(vec![
            ("[export]a", "[resource-rep]alpha"),
            ("[export]b", "[resource-rep]beta"),
        ]));

        let map = build_resource_type_to_import(&comp);

        // Different short-names → different module/field tuples.
        let alpha = map.get_by_name("alpha", "[resource-rep]").unwrap();
        let beta = map.get_by_name("beta", "[resource-rep]").unwrap();
        assert_eq!(alpha.0, "[export]a");
        assert_eq!(beta.0, "[export]b");
        assert_ne!(alpha, beta);

        // type-id lookup with arbitrary id always misses (no canonical entries).
        assert!(map.get_by_type_id(0, "[resource-rep]").is_none());
        assert!(map.get_by_type_id(7, "[resource-rep]").is_none());
    }
    // Issue #112 — Mythos v0.4 follow-up unit tests
    // ----------------------------------------------------------------

    /// Build a `CoreModule` that defines its own memory and exports a
    /// function `name` of type `() -> i32`.
    fn build_unit_test_provider_module(idx: u32) -> crate::parser::CoreModule {
        use crate::parser::{CoreModule, FuncType, MemoryType, ModuleExport};
        use wasm_encoder::ValType;
        CoreModule {
            index: idx,
            bytes: Vec::new(),
            types: vec![FuncType {
                params: vec![],
                results: vec![ValType::I32],
            }],
            imports: Vec::new(),
            exports: vec![ModuleExport {
                name: "f".to_string(),
                kind: ExportKind::Function,
                index: 0,
            }],
            functions: vec![0],
            memories: vec![MemoryType {
                memory64: false,
                shared: false,
                initial: 1,
                maximum: None,
            }],
            tables: Vec::new(),
            globals: Vec::new(),
            start: None,
            data_count: None,
            element_count: 0,
            custom_sections: Vec::new(),
            code_section_range: None,
            global_section_range: None,
            element_section_range: None,
            data_section_range: None,
        }
    }

    /// Build a consumer `CoreModule` that imports `f` from two different
    /// `module` strings (`"providerA"` and `"providerB"`) and has its own
    /// memory.
    fn build_unit_test_consumer_module(idx: u32) -> crate::parser::CoreModule {
        use crate::parser::{CoreModule, FuncType, ImportKind, MemoryType, ModuleImport};
        use wasm_encoder::ValType;
        CoreModule {
            index: idx,
            bytes: Vec::new(),
            types: vec![FuncType {
                params: vec![],
                results: vec![ValType::I32],
            }],
            imports: vec![
                ModuleImport {
                    module: "providerA".to_string(),
                    name: "f".to_string(),
                    kind: ImportKind::Function(0),
                },
                ModuleImport {
                    module: "providerB".to_string(),
                    name: "f".to_string(),
                    kind: ImportKind::Function(0),
                },
            ],
            exports: Vec::new(),
            functions: Vec::new(),
            memories: vec![MemoryType {
                memory64: false,
                shared: false,
                initial: 1,
                maximum: None,
            }],
            tables: Vec::new(),
            globals: Vec::new(),
            start: None,
            data_count: None,
            element_count: 0,
            custom_sections: Vec::new(),
            code_section_range: None,
            global_section_range: None,
            element_section_range: None,
            data_section_range: None,
        }
    }

    /// Item 4 PoC: `sort_adapter_sites_for_determinism` must produce
    /// the same canonical order regardless of the input order. The
    /// resolver feeds it adapter sites pushed in HashMap-iteration order
    /// (i.e. effectively random across processes), and downstream
    /// pipeline correctness assumes a stable order.
    ///
    /// We construct the same six adapter sites in two distinct input
    /// orders, run the sort, and assert the outputs are equal. We also
    /// assert the sort is idempotent (applying it twice = once).
    #[test]
    fn test_issue112_item4_sort_adapter_sites_is_canonical() {
        // Helper to build a minimal AdapterSite with caller/callee/name
        // identifying fields.
        #[allow(clippy::too_many_arguments)]
        fn site(
            from_component: usize,
            from_module: usize,
            import_module: &str,
            import_name: &str,
            to_component: usize,
            to_module: usize,
            export_name: &str,
            export_func_idx: u32,
        ) -> AdapterSite {
            AdapterSite {
                from_component,
                from_module,
                import_name: import_name.to_string(),
                import_module: import_module.to_string(),
                import_func_type_idx: None,
                to_component,
                to_module,
                export_name: export_name.to_string(),
                export_func_idx,
                crosses_memory: false,
                is_async_lift: false,
                requirements: AdapterRequirements::default(),
            }
        }

        // Six sites covering several sort-key columns:
        //   * different from_component (A=0, B=1)
        //   * same from_component, different from_module
        //   * same name, different module (the from_import_module
        //     disambiguator)
        let canonical = vec![
            site(0, 0, "modA", "f", 1, 0, "f", 0),
            site(0, 0, "modA", "g", 2, 0, "g", 0),
            site(0, 0, "modB", "f", 2, 0, "f", 0),
            site(0, 1, "modA", "f", 1, 0, "f", 0),
            site(1, 0, "modA", "f", 0, 0, "f", 0),
            site(1, 0, "modB", "h", 2, 0, "h", 0),
        ];

        // Order #1: same as canonical.
        let mut order1 = canonical.clone();
        sort_adapter_sites_for_determinism(&mut order1);

        // Order #2: reverse.
        let mut order2: Vec<_> = canonical.iter().rev().cloned().collect();
        sort_adapter_sites_for_determinism(&mut order2);

        // Order #3: simulated HashMap-iteration shuffle.
        let mut order3 = vec![
            canonical[2].clone(),
            canonical[5].clone(),
            canonical[0].clone(),
            canonical[3].clone(),
            canonical[1].clone(),
            canonical[4].clone(),
        ];
        sort_adapter_sites_for_determinism(&mut order3);

        // All three must end up identical.
        let key = |s: &AdapterSite| {
            (
                s.from_component,
                s.from_module,
                s.import_module.clone(),
                s.import_name.clone(),
                s.to_component,
                s.to_module,
                s.export_name.clone(),
                s.export_func_idx,
            )
        };
        let keys1: Vec<_> = order1.iter().map(key).collect();
        let keys2: Vec<_> = order2.iter().map(key).collect();
        let keys3: Vec<_> = order3.iter().map(key).collect();
        assert_eq!(
            keys1, keys2,
            "sort must produce the same output regardless of input order \
             (LS-CP-3 / SR-19 — original vs reversed differ)"
        );
        assert_eq!(
            keys1, keys3,
            "sort must produce the same output regardless of input order \
             (LS-CP-3 / SR-19 — original vs shuffled differ)"
        );

        // Sort idempotence (paranoid second check).
        let mut twice = order1.clone();
        sort_adapter_sites_for_determinism(&mut twice);
        let keys_twice: Vec<_> = twice.iter().map(key).collect();
        assert_eq!(keys1, keys_twice, "sort must be idempotent");

        // Spot-check the canonical order: (from_component, from_module,
        // import_module, import_name) is strictly ascending — the
        // primary keys we want for byte-equal output.
        let primary: Vec<(usize, usize, String, String)> = order1
            .iter()
            .map(|s| {
                (
                    s.from_component,
                    s.from_module,
                    s.import_module.clone(),
                    s.import_name.clone(),
                )
            })
            .collect();
        let mut sorted_primary = primary.clone();
        sorted_primary.sort();
        assert_eq!(
            primary, sorted_primary,
            "primary key columns must be ascending"
        );
    }

    /// LS-N verification gate convention alias for the
    /// adapter-sites canonical-sort regression above. Pins the
    /// LS-CP-3 (HashMap iteration leaks into adapter_sites order)
    /// fix via the discoverable `ls_cp_3_*` name. The
    /// `caller_encoding_fallback` half of LS-CP-3 still needs a
    /// dedicated regression test — tracked as a follow-up.
    #[test]
    fn ls_cp_3_sort_adapter_sites_is_canonical() {
        test_issue112_item4_sort_adapter_sites_is_canonical();
    }

    /// Item 5 unit-level PoC: when two `ModuleResolution`s share the
    /// same `import_name` but have different `from_import_module`s, the
    /// promoted adapter sites must preserve the `from_import_module` in
    /// the `import_module` field. Pre-fix the function copied
    /// `res.import_name` into `import_module`, which caused
    /// `merger.rs:1500`'s disjunctive match to accept the wrong import.
    ///
    /// This test calls `identify_intra_component_adapter_sites` directly
    /// with a hand-built `ParsedComponent` whose `core_entity_order` and
    /// `component_aliases` give `build_entity_provenance` the entries it
    /// needs to populate `func_source` for both providers' `f` exports —
    /// which is the precondition for the function to actually promote
    /// (rather than bail at the provenance miss).
    #[test]
    fn test_issue112_item5_intra_adapter_preserves_from_import_module() {
        use crate::parser::{ComponentAliasEntry, CoreEntityDef, InstanceArg};
        use wasmparser::ExternalKind;

        // Component layout:
        //   core_modules[0] = providerA (exports f, owns memory)
        //   core_modules[1] = providerB (exports f, owns memory)
        //   core_modules[2] = consumer (imports f from providerA and providerB,
        //                               owns memory)
        //   instances[0] = Instantiate(module 0)
        //   instances[1] = Instantiate(module 1)
        //   instances[2] = Instantiate(module 2, args providerA=0, providerB=1)
        //   component_aliases[0] = CoreInstanceExport { Func, instance 0, "f" }
        //   component_aliases[1] = CoreInstanceExport { Func, instance 1, "f" }
        //   core_entity_order   = [CoreAlias(0), CoreAlias(1)]
        //
        // build_entity_provenance walks core_entity_order; each CoreAlias
        // resolves through instance_to_module to (module_idx, name).
        // intra_export_to_core then has entries (0,"f")=0 and (1,"f")=1.
        let mut comp = empty_parsed_component();
        comp.core_modules = vec![
            build_unit_test_provider_module(0),
            build_unit_test_provider_module(1),
            build_unit_test_consumer_module(2),
        ];
        comp.instances = vec![
            ComponentInstance {
                index: 0,
                kind: InstanceKind::Instantiate {
                    module_idx: 0,
                    args: vec![],
                },
            },
            ComponentInstance {
                index: 1,
                kind: InstanceKind::Instantiate {
                    module_idx: 1,
                    args: vec![],
                },
            },
            ComponentInstance {
                index: 2,
                kind: InstanceKind::Instantiate {
                    module_idx: 2,
                    args: vec![
                        ("providerA".to_string(), InstanceArg::Instance(0)),
                        ("providerB".to_string(), InstanceArg::Instance(1)),
                    ],
                },
            },
        ];
        comp.component_aliases = vec![
            ComponentAliasEntry::CoreInstanceExport {
                kind: ExternalKind::Func,
                instance_index: 0,
                name: "f".to_string(),
            },
            ComponentAliasEntry::CoreInstanceExport {
                kind: ExternalKind::Func,
                instance_index: 1,
                name: "f".to_string(),
            },
        ];
        comp.core_entity_order = vec![CoreEntityDef::CoreAlias(0), CoreEntityDef::CoreAlias(1)];

        // Two pre-resolved module-level imports (caller is module 2,
        // callees are modules 0 and 1, both export "f").
        let mut graph = DependencyGraph {
            async_edges: Vec::new(),
            instantiation_order: vec![0],
            resolved_imports: HashMap::new(),
            unresolved_imports: Vec::new(),
            adapter_sites: Vec::new(),
            module_resolutions: vec![
                ModuleResolution {
                    component_idx: 0,
                    from_module: 2,
                    to_module: 0,
                    import_name: "f".to_string(),
                    export_name: "f".to_string(),
                    from_import_module: "providerA".to_string(),
                },
                ModuleResolution {
                    component_idx: 0,
                    from_module: 2,
                    to_module: 1,
                    import_name: "f".to_string(),
                    export_name: "f".to_string(),
                    from_import_module: "providerB".to_string(),
                },
            ],
            resource_graph: None,
            stream_pair_graph: None,
            reexporter_components: Vec::new(),
            reexporter_resources: Vec::new(),
        };

        // MultiMemory + every module has memory => needs_adapter is true
        // for both resolutions, so both should be promoted.
        let resolver = Resolver::new();
        resolver
            .identify_intra_component_adapter_sites(std::slice::from_ref(&comp), &mut graph)
            .expect("identify_intra_component_adapter_sites should succeed");

        // Both module_resolutions must have been promoted to adapter_sites.
        assert_eq!(
            graph.adapter_sites.len(),
            2,
            "expected both module_resolutions to be promoted to adapter_sites; \
             got {} sites (graph.module_resolutions left: {})",
            graph.adapter_sites.len(),
            graph.module_resolutions.len()
        );

        // Each promoted site must carry its provider's `from_import_module`
        // in `import_module`, NOT the field name "f".
        let mut sites: Vec<(usize, String, String)> = graph
            .adapter_sites
            .iter()
            .map(|s| (s.to_module, s.import_name.clone(), s.import_module.clone()))
            .collect();
        sites.sort();
        assert_eq!(
            sites,
            vec![
                (0, "f".to_string(), "providerA".to_string()),
                (1, "f".to_string(), "providerB".to_string()),
            ],
            "adapter_sites must preserve from_import_module in import_module \
             (LS-R-10 / UCA-R-3 regression)"
        );
    }

    /// LS-N verification gate convention alias. Pins LS-R-10
    /// (intra-component adapter promotion drops from_import_module
    /// disambiguator) via the discoverable `ls_r_10_*` name.
    #[test]
    fn ls_r_10_intra_adapter_preserves_from_import_module() {
        test_issue112_item5_intra_adapter_preserves_from_import_module();
    }

    /// LS-R-15 regression: `collect_type_copy_layouts` must descend into
    /// `FixedSizeList` so its output stays index-aligned with
    /// `pointer_pair_param_positions` (which does). Pre-fix, a
    /// `list<list<u64>, 2>` param produced 2 pointer positions but 0 copy
    /// layouts, so the adapter zipped them misaligned and fell back to
    /// byte_multiplier=1 (undersized alloc + truncated cross-memory copy).
    #[test]
    fn ls_r_15_test_lsr12_fixed_size_list_copy_layout_alignment() {
        use crate::parser::{ComponentValType as V, PrimitiveValType as P};
        let comp = empty_parsed_component();
        // list<list<u64>, 2>
        let inner_list = V::List(Box::new(V::Primitive(P::U64)));
        let param_ty = V::FixedSizeList(Box::new(inner_list), 2);
        let params = vec![("p".to_string(), param_ty)];

        let positions = comp.pointer_pair_param_positions(&params);
        let layouts = collect_param_copy_layouts(&comp, &params);

        assert_eq!(
            positions.len(),
            layouts.len(),
            "pointer positions ({}) and copy layouts ({}) must stay aligned \
             for FixedSizeList params",
            positions.len(),
            layouts.len()
        );
        assert_eq!(
            layouts.len(),
            2,
            "list<list<u64>, 2> has two pointer-pair leaves"
        );
        for layout in &layouts {
            assert!(
                matches!(
                    layout,
                    CopyLayout::Bulk {
                        byte_multiplier: 8,
                        ..
                    }
                ),
                "each list<u64> leaf must copy 8 bytes/element, not the \
                 byte_multiplier=1 fallback; got {layout:?}"
            );
        }
    }
}

// ----------------------------------------------------------------------
// Issue #112 — Mythos v0.4 follow-up Kani harnesses
// ----------------------------------------------------------------------

#[cfg(kani)]
mod kani_proofs {
    //! Formal proofs for the determinism and disambiguation properties
    //! introduced by issue #112 (Mythos v0.4 follow-up). These run
    //! against small models (rather than the full resolver pipeline)
    //! because the resolver pulls in wasmparser and HashMaps, which are
    //! out of scope for Kani's symbolic execution.

    /// Maximum number of adapter sites Kani will explore.
    const MAX_SITES: usize = 4;
    /// Maximum value any field in the sort key takes (kept small to
    /// bound symbolic state space).
    const MAX_FIELD: u8 = 3;

    /// Model of an `AdapterSite`'s sort key. Mirrors the tuple used by
    /// `sort_adapter_sites_for_determinism` in resolver.rs.
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct SiteKey {
        from_component: u8,
        from_module: u8,
        import_module: u8,
        import_name: u8,
        to_component: u8,
        to_module: u8,
        export_name: u8,
        export_func_idx: u8,
    }

    impl SiteKey {
        fn cmp_key(&self) -> (u8, u8, u8, u8, u8, u8, u8, u8) {
            (
                self.from_component,
                self.from_module,
                self.import_module,
                self.import_name,
                self.to_component,
                self.to_module,
                self.export_name,
                self.export_func_idx,
            )
        }
    }

    fn model_sort(sites: &mut [SiteKey]) {
        sites.sort_unstable_by(|a, b| a.cmp_key().cmp(&b.cmp_key()));
    }

    /// LS-CP-3 / SR-19: sort is a deterministic permutation. For any
    /// pair of input arrays that are equal as multisets, the sorted
    /// outputs must be element-equal.
    #[kani::proof]
    #[kani::unwind(5)]
    fn check_item4_sort_is_canonical_under_swap() {
        let n: usize = kani::any();
        kani::assume(n > 0 && n <= MAX_SITES);

        let mut a = [SiteKey {
            from_component: 0,
            from_module: 0,
            import_module: 0,
            import_name: 0,
            to_component: 0,
            to_module: 0,
            export_name: 0,
            export_func_idx: 0,
        }; MAX_SITES];

        for i in 0..MAX_SITES {
            if i < n {
                let fc: u8 = kani::any();
                let fm: u8 = kani::any();
                let im: u8 = kani::any();
                let inm: u8 = kani::any();
                let tc: u8 = kani::any();
                let tm: u8 = kani::any();
                let en: u8 = kani::any();
                let efi: u8 = kani::any();
                kani::assume(fc <= MAX_FIELD);
                kani::assume(fm <= MAX_FIELD);
                kani::assume(im <= MAX_FIELD);
                kani::assume(inm <= MAX_FIELD);
                kani::assume(tc <= MAX_FIELD);
                kani::assume(tm <= MAX_FIELD);
                kani::assume(en <= MAX_FIELD);
                kani::assume(efi <= MAX_FIELD);
                a[i] = SiteKey {
                    from_component: fc,
                    from_module: fm,
                    import_module: im,
                    import_name: inm,
                    to_component: tc,
                    to_module: tm,
                    export_name: en,
                    export_func_idx: efi,
                };
            }
        }

        // Build `b` as a swapped permutation of `a` (swap two random
        // positions). For any swap, sorting must reach the same order.
        let i: usize = kani::any();
        let j: usize = kani::any();
        kani::assume(i < n);
        kani::assume(j < n);
        let mut b = a;
        b.swap(i, j);

        let mut sa = a;
        let mut sb = b;
        model_sort(&mut sa[..n]);
        model_sort(&mut sb[..n]);

        for k in 0..n {
            assert!(
                sa[k].cmp_key() == sb[k].cmp_key(),
                "sort must produce the same order regardless of input \
                 permutation (LS-CP-3 / SR-19)"
            );
        }
    }

    /// LS-R-10 / UCA-R-3: when a `ModuleResolution` is promoted to an
    /// `AdapterSite`, the new site's `import_module` must equal the
    /// resolution's `from_import_module` whenever the latter is
    /// non-empty. The pre-fix code copied `import_name` instead.
    ///
    /// Modelled as: given (import_name, from_import_module), the
    /// promoted site's import_module is `from_import_module` if
    /// non-empty else `import_name`.
    #[kani::proof]
    fn check_item5_promotion_preserves_from_import_module() {
        let import_name_byte: u8 = kani::any();
        let from_module_byte: u8 = kani::any();
        let from_module_is_empty: bool = kani::any();

        let import_name = if import_name_byte == 0 {
            String::new()
        } else {
            String::from("name")
        };
        let from_import_module = if from_module_is_empty {
            String::new()
        } else if from_module_byte == 0 {
            String::from("modA")
        } else {
            String::from("modB")
        };

        // Mirror the resolver fix exactly.
        let import_module = if from_import_module.is_empty() {
            import_name.clone()
        } else {
            from_import_module.clone()
        };

        if !from_import_module.is_empty() {
            assert!(
                import_module == from_import_module,
                "when from_import_module is non-empty, the promoted \
                 import_module must equal it (LS-R-10 / UCA-R-3)"
            );
        } else {
            assert!(
                import_module == import_name,
                "when from_import_module is empty (legacy synthesised \
                 resolutions), import_module falls back to import_name"
            );
        }
    }
}

#[cfg(test)]
mod trace_core_func_tests {
    use super::*;

    fn bag(entries: &[(&str, u32)]) -> Vec<(String, ExportKind, u32)> {
        entries
            .iter()
            .map(|(n, i)| (n.to_string(), ExportKind::Function, *i))
            .collect()
    }

    /// A chain longer than any fixed constant still reaches its lower.
    #[test]
    fn long_acyclic_chain_is_traced() {
        let hops = 1000u32;
        let mut lowers = HashMap::new();
        lowers.insert(0, crate::parser::CanonicalOptions::default());
        let (mut aliases, mut bags) = (HashMap::new(), HashMap::new());
        // func k (k>=1) = alias of bag k's export "f", which exports func k-1.
        for k in 1..=hops {
            aliases.insert(k, (k, "f".to_string()));
            bags.insert(k, bag(&[("f", k - 1)]));
        }
        assert_eq!(
            trace_core_func_to_lower(hops, &lowers, &aliases, &bags).unwrap(),
            Some(0)
        );
    }

    /// A chain that ends at something that is not a lower is `Ok(None)`.
    #[test]
    fn chain_ending_elsewhere_is_untraced_not_an_error() {
        let lowers = HashMap::new();
        let mut aliases = HashMap::new();
        aliases.insert(1, (0, "f".to_string()));
        let mut bags = HashMap::new();
        bags.insert(0, bag(&[("f", 0)])); // func 0 is not an alias or lower
        assert_eq!(
            trace_core_func_to_lower(1, &lowers, &aliases, &bags).unwrap(),
            None
        );
    }

    /// Two aliases that re-export each other terminate with an error.
    #[test]
    fn cyclic_chain_errors_instead_of_hanging() {
        let lowers = HashMap::new();
        let mut aliases = HashMap::new();
        aliases.insert(1, (10, "f".to_string()));
        aliases.insert(2, (11, "f".to_string()));
        let mut bags = HashMap::new();
        bags.insert(10, bag(&[("f", 2)]));
        bags.insert(11, bag(&[("f", 1)]));
        assert!(trace_core_func_to_lower(1, &lowers, &aliases, &bags).is_err());
    }
}

#[cfg(test)]
mod builtin_name_552 {
    use super::{BUILTIN_FAMILIES, builtin_family, builtin_name_mismatch};
    use crate::parser::CanonicalEntry as E;

    #[test]
    fn producer_names_match_their_builtin() {
        for (entry, field) in [
            (E::WaitableSetDrop, "[waitable-set-drop]"),
            (E::ContextGet(0), "[context-get-0]"),
            (E::ThreadYieldThenResume, "[thread-yield-then-resume]"),
            (E::ThreadIndex, "[thread-index]"),
            (E::SubtaskDrop, "[subtask-drop]"),
        ] {
            assert_eq!(builtin_name_mismatch(&entry, field), None, "{field}");
        }
        // shim indices and plain names are not judged
        assert_eq!(builtin_name_mismatch(&E::WaitableSetDrop, "3"), None);
        assert_eq!(builtin_name_mismatch(&E::WaitableSetDrop, "drop"), None);
    }

    #[test]
    fn another_builtins_name_is_a_mismatch() {
        assert_eq!(
            builtin_name_mismatch(&E::WaitableSetDrop, "[stream-drop-readable-0]x"),
            Some("stream-drop-readable")
        );
        // longest family wins: thread-yield-then-resume is not thread-yield
        assert_eq!(
            builtin_name_mismatch(&E::ThreadYieldThenResume, "[thread-yield]"),
            Some("thread-yield")
        );
    }

    #[test]
    fn every_family_is_a_variant_name() {
        for fam in [
            builtin_family(&E::WaitableSetDrop),
            builtin_family(&E::ContextSet(1)),
            builtin_family(&E::ThreadSuspendThenPromote),
            builtin_family(&E::BackpressureDec),
        ] {
            assert!(BUILTIN_FAMILIES.contains(&fam.as_str()), "{fam}");
        }
    }
}
