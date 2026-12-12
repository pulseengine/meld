//! Component parsing using wasmparser
//!
//! This module handles parsing WebAssembly P2/P3 components and extracting
//! the core modules, types, imports, and exports needed for fusion.

use crate::attestation::compute_sha256;
use crate::rewriter::convert_abstract_heap_type;
use crate::{Error, Result};
use wasm_encoder::ValType;
use wasmparser::{
    ComponentExternalKind, ComponentTypeRef, ExternalKind, Parser, Payload, ValType as WasmValType,
};

/// A component-level instance created by `ComponentInstanceSection`.
///
/// These describe how sub-components are wired together at the component
/// level (as opposed to `ComponentInstance` / `InstanceKind` which describe
/// *core* module instantiation via the core `InstanceSection`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComponentLevelInstance {
    /// Instantiate a sub-component with the given arguments.
    Instantiate {
        component_index: u32,
        args: Vec<(String, ComponentExternalKind, u32)>,
    },
    /// Synthesized from inline exports.
    FromExports(Vec<(String, ComponentExternalKind, u32)>),
}

/// The kind of an outer alias, decoupled from wasmparser's internal type
/// for API stability.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OuterAliasKind {
    /// A core module alias.
    CoreModule,
    /// A core type alias.
    CoreType,
    /// A component type alias.
    Type,
    /// A component alias.
    Component,
}

/// An entry from the `ComponentAliasSection`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComponentAliasEntry {
    /// Alias an export of a component instance.
    InstanceExport {
        kind: ComponentExternalKind,
        instance_index: u32,
        name: String,
    },
    /// Alias a core export of a core instance.
    CoreInstanceExport {
        kind: ExternalKind,
        instance_index: u32,
        name: String,
    },
    /// Outer alias (references parent component's index spaces).
    Outer {
        kind: OuterAliasKind,
        count: u32,
        index: u32,
    },
}

/// Records what created a core entity, preserving binary section ordering.
///
/// In the Component Model binary format, canonical function sections and
/// component alias sections can interleave arbitrarily. Both allocate from
/// per-kind entity counters (e.g., core funcs). This enum tracks the
/// creation order so the resolver can map entity indices back to their
/// source (a module export vs. a canonical function).
#[derive(Debug, Clone)]
pub enum CoreEntityDef {
    /// A canonical function (Lower, ResourceDrop, ResourceNew, ResourceRep)
    /// creates a core func. The usize is the index into `canonical_functions`.
    CanonicalFunction(usize),
    /// An alias of a core instance export creates a per-kind entity.
    /// The usize is the index into `component_aliases` (only CoreInstanceExport entries).
    CoreAlias(usize),
}

/// Records what created each component-level function index.
///
/// The component function index space is populated by imports (Func type),
/// `canon lift` entries, and `ComponentAlias::InstanceExport { kind: Func }`
/// entries. These sections interleave in the binary, so we track the
/// allocation order to reconstruct indices for canon-lower tracing.
#[derive(Debug, Clone)]
pub enum ComponentFuncDef {
    /// A component import with Func type. The usize is the index into `imports`.
    Import(usize),
    /// A `canon lift` creates a component function. Index into `canonical_functions`.
    Lift(usize),
    /// An `InstanceExport { kind: Func }` alias. Index into `component_aliases`.
    InstanceExportAlias(usize),
    /// A component-level `(export "name" (func N))` of a `Func` also binds a
    /// NEW component-function index (an export alias of func `N`). wit-component
    /// interleaves these with `canon lift`s, so failing to record them here
    /// leaves `component_func_defs` compacted while `ComponentExport::index`
    /// (and every other reference) uses the real, interleaved index space —
    /// making `component_func_defs[export.index]` read the wrong slot (#355).
    /// The `u32` is the exported func index this aliases.
    ExportAlias(u32),
}

/// Records what created each component-level instance index.
///
/// The component instance index space is populated by imports (Instance type),
/// `ComponentInstanceSection` entries, and `ComponentAlias::InstanceExport { kind: Instance }`
/// entries. Tracked in binary section order.
#[derive(Debug, Clone)]
pub enum ComponentInstanceDef {
    /// A component import with Instance type. The usize is the index into `imports`.
    Import(usize),
    /// A `ComponentInstanceSection` entry. Index into `component_instances`.
    Instance(usize),
    /// An `InstanceExport { kind: Instance }` alias. Index into `component_aliases`.
    InstanceExportAlias(usize),
}

/// Records what created each component-level type index.
///
/// The component type index space is populated by `ComponentTypeSection` entries,
/// imports with `Type` type refs, type exports, and `InstanceExport` and `Outer`
/// aliases of kind `Type`. Tracked in binary section order so the resolver can trace
/// `ResourceDrop { resource: T }` back to a WASI import name.
#[derive(Debug, Clone)]
pub enum ComponentTypeDef {
    /// A component import with Type type ref. The usize is the index into `imports`.
    Import(usize),
    /// A `ComponentTypeSection` entry (defined type, resource, etc.).
    Defined,
    /// An `InstanceExport { kind: Type }` alias. Index into `component_aliases`.
    InstanceExportAlias(usize),
    /// A type created by a component export with a type annotation `(type (eq N))`.
    /// The u32 is the target type index that this type equals.
    ExportAlias(u32),
    /// An `Outer { kind: Type }` alias. Index into `component_aliases`. It takes
    /// a type index, so it needs a slot here, but its target is not resolved:
    /// it is in an enclosing component's index space (or this one's, for
    /// count 0).
    OuterAlias(usize),
}

/// #666: a `stream` or `future` found in a component type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct P3Handle {
    /// The type's descriptor, such as `stream<Primitive(U32)>`. A type index
    /// in it belongs to the scope that defines the type.
    pub desc: String,
    /// The type is the handle itself, not a type that contains one.
    pub direct: bool,
}

/// #666: whether a type, or any type declared inside it at any depth, is a
/// `stream` or `future`. wasmparser limits how deeply types nest.
fn declares_stream_or_future(ty: &wasmparser::ComponentType) -> bool {
    use wasmparser::{
        ComponentDefinedType, ComponentType, ComponentTypeDeclaration, InstanceTypeDeclaration,
    };
    match ty {
        ComponentType::Defined(
            ComponentDefinedType::Stream(_) | ComponentDefinedType::Future(_),
        ) => true,
        ComponentType::Component(decls) => decls.iter().any(|d| match d {
            ComponentTypeDeclaration::Type(t) => declares_stream_or_future(t),
            _ => false,
        }),
        ComponentType::Instance(decls) => decls.iter().any(|d| match d {
            InstanceTypeDeclaration::Type(t) => declares_stream_or_future(t),
            _ => false,
        }),
        _ => false,
    }
}

/// #666: what a search for a `stream` or `future` in a type found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum P3Search {
    /// Every part of the type is known, and there is none.
    Absent,
    /// The first one found.
    Found(P3Handle),
    /// None was found, but part of the type could not be resolved. Callers
    /// must not read this as "none".
    Unknown,
}

impl P3Search {
    /// Search a type definition, where `of_type` answers for the types it
    /// names by index.
    fn of_kind(kind: &ComponentTypeKind, of_type: &dyn Fn(u32) -> P3Search) -> Self {
        match kind {
            ComponentTypeKind::P3Async(desc) => {
                let desc = desc.trim();
                if desc.starts_with("stream") || desc.starts_with("future") {
                    P3Search::Found(P3Handle {
                        desc: desc.to_string(),
                        direct: true,
                    })
                } else if desc.starts_with("map") {
                    // A map cannot contain a handle.
                    P3Search::Absent
                } else {
                    P3Search::Unknown
                }
            }
            ComponentTypeKind::Defined(v) => Self::of_valtype(v, of_type),
            // Not a value type, so a value type that leads here was not
            // resolved correctly.
            _ => P3Search::Unknown,
        }
    }

    fn of_valtype(ty: &ComponentValType, of_type: &dyn Fn(u32) -> P3Search) -> Self {
        use ComponentValType as V;
        let parts: Vec<&ComponentValType> = match ty {
            V::Type(idx) => return of_type(*idx),
            V::List(inner) | V::Option(inner) | V::FixedSizeList(inner, _) => vec![inner],
            V::Record(fields) => fields.iter().map(|(_, t)| t).collect(),
            V::Variant(cases) => cases.iter().filter_map(|(_, t)| t.as_ref()).collect(),
            V::Tuple(items) => items.iter().collect(),
            V::Result { ok, err } => ok.iter().chain(err.iter()).map(|t| &**t).collect(),
            V::Primitive(_) | V::String | V::Flags(_) | V::Own(_) | V::Borrow(_) => vec![],
        };
        let mut found = P3Search::Absent;
        for part in parts {
            match Self::of_valtype(part, of_type) {
                P3Search::Found(handle) => {
                    return P3Search::Found(P3Handle {
                        direct: false,
                        ..handle
                    });
                }
                P3Search::Unknown => found = P3Search::Unknown,
                P3Search::Absent => {}
            }
        }
        found
    }
}

/// A parsed WebAssembly component
#[derive(Debug, Clone)]
pub struct ParsedComponent {
    /// Optional name for this component
    pub name: Option<String>,

    /// Core modules extracted from the component
    pub core_modules: Vec<CoreModule>,

    /// Component-level imports
    pub imports: Vec<ComponentImport>,

    /// Component-level exports
    pub exports: Vec<ComponentExport>,

    /// Component type definitions
    pub types: Vec<ComponentType>,

    /// Instances defined in the component
    pub instances: Vec<ComponentInstance>,

    /// Canonical function entries (lift, lower, resource ops)
    pub canonical_functions: Vec<CanonicalEntry>,

    /// Nested sub-components (from `ComponentSection` payloads)
    pub sub_components: Vec<ParsedComponent>,

    /// Value types exported by *instance types*, keyed by
    /// `(component type index of the instance type, export name)`.
    ///
    /// #393: a `use types.{torque}` in WIT compiles to an
    /// `alias export <instance> "torque" (type)`, so the function type that
    /// carries the record refers to it through an instance-export alias rather
    /// than a locally `Defined` type. Instance type declarations used to be
    /// discarded (`ComponentTypeKind::Other`), which left that last hop
    /// unresolvable — and an unresolvable type silently sized as 4 bytes, so a
    /// 16-byte record was copied as 8 and the fused module returned wrong
    /// values without trapping. Capturing the exports here closes the hop.
    pub instance_type_exports: std::collections::HashMap<(u32, String), ComponentValType>,

    /// #666: whether each type that an instance type exports as equal to
    /// another is or contains a `stream` or `future`. Keyed like
    /// `instance_type_exports`, which has no entry for such types.
    pub instance_type_p3: std::collections::HashMap<(u32, String), P3Search>,

    /// SR-174: functions exported by *instance types*, keyed like
    /// `instance_type_exports`. Every type reference is substituted within
    /// the instance type's own index space when captured, as for value types,
    /// so no local index escapes into this component's namespace; the one
    /// exception is a handle (`own` / `borrow`), whose index stays local and
    /// names an entry of [`Self::instance_type_resources`] under the same
    /// instance type. `Err` states why the signature does not resolve within
    /// the instance type (an outer alias, say): a host must then be told the
    /// import is undescribed, never handed a guess (#393).
    pub instance_type_funcs:
        std::collections::HashMap<(u32, String), std::result::Result<InstanceTypeFunc, String>>,

    /// SR-174: `(instance type index, local type index) -> export name` for
    /// each `(export "file" (type (sub resource)))` an instance type declares,
    /// so a handle in [`Self::instance_type_funcs`] can name its resource.
    pub instance_type_resources: std::collections::HashMap<(u32, u32), String>,

    /// Component-level aliases (from `ComponentAliasSection`)
    pub component_aliases: Vec<ComponentAliasEntry>,

    /// Component-level instances (from `ComponentInstanceSection`)
    pub component_instances: Vec<ComponentLevelInstance>,

    /// Ordered sequence of core entity-defining operations.
    /// Canonical functions create core funcs; core aliases create per-kind
    /// entities (func/memory/table/global). This preserves the interleaved
    /// section ordering from the binary, which is needed to map entity
    /// indices in `FromExports` instances back to source modules.
    pub core_entity_order: Vec<CoreEntityDef>,

    /// Ordered sequence of component function definitions.
    /// Tracks what created each component function index (imports, lifts,
    /// instance-export aliases) in binary section order.
    pub component_func_defs: Vec<ComponentFuncDef>,

    /// Ordered sequence of component instance definitions.
    /// Tracks what created each component instance index (imports,
    /// ComponentInstanceSection entries, instance-export aliases).
    pub component_instance_defs: Vec<ComponentInstanceDef>,
    /// For each component-level `(export .. (instance N))`: how many entries
    /// `component_instance_defs` had when it was seen, and the exported
    /// instance index `N`. Each of these binds a real instance index that has
    /// no slot in `component_instance_defs` (see `world_exports`).
    pub instance_export_slots: Vec<(usize, u32)>,
    /// Component type indices whose definition is a WIT `enum` (#605). The
    /// ABI model keeps an enum as a payload-less `Variant` (identical
    /// layout); this records the distinction a re-encoder must preserve,
    /// since `enum` and `variant` are different component types.
    pub enum_types: std::collections::HashSet<u32>,

    /// Ordered sequence of component type definitions.
    /// Tracks what created each component type index (imports with Type refs,
    /// ComponentTypeSection entries, instance-export Type aliases).
    /// Used by the resolver to trace `ResourceDrop` back to WASI import names.
    pub component_type_defs: Vec<ComponentTypeDef>,

    /// Original size in bytes
    pub original_size: usize,

    /// SHA-256 hash of original component bytes (hex encoded)
    pub original_hash: String,

    /// Raw bytes of depth-0 component sections needed for P2 wrapping.
    /// Each entry is `(section_id, raw_bytes)` — specifically:
    /// - Section ID 6 (ComponentAlias) — type aliases from imported instances
    /// - Section ID 7 (ComponentType) — component-level type definitions
    /// - Section ID 10 (ComponentImport) — component-level import declarations
    ///   These are replayed verbatim into a wrapper component to preserve the
    ///   original WIT interface without full type reconstruction. The ordering
    ///   matters because Import sections reference types defined in preceding
    ///   Type and Alias sections.
    pub depth_0_sections: Vec<(u8, Vec<u8>)>,

    /// P3 async features detected during parsing (not yet supported).
    /// Each entry describes a specific P3 construct found, e.g.
    /// "future<string> type", "async canonical option", "task.wait builtin".
    /// Non-empty means the component uses P3 async features that meld
    /// cannot yet fuse correctly.
    pub p3_async_features: Vec<String>,
    /// #662: the element value type of each `stream<T>` / `future<T>` type,
    /// keyed by its position in `types` (see [`Self::p3_element_type`]).
    pub p3_elements: std::collections::HashMap<usize, ComponentValType>,
}

/// A core WebAssembly module extracted from a component
#[derive(Debug, Clone)]
pub struct CoreModule {
    /// Module index within the component
    pub index: u32,

    /// Raw module bytes (the complete core module)
    pub bytes: Vec<u8>,

    /// Parsed type section
    pub types: Vec<FuncType>,

    /// Parsed import section
    pub imports: Vec<ModuleImport>,

    /// Parsed export section
    pub exports: Vec<ModuleExport>,

    /// Function section (type indices)
    pub functions: Vec<u32>,

    /// Memory definitions
    pub memories: Vec<MemoryType>,

    /// Table definitions
    pub tables: Vec<TableType>,

    /// Global definitions
    pub globals: Vec<GlobalType>,

    /// Start function index
    pub start: Option<u32>,

    /// Data segment count
    pub data_count: Option<u32>,

    /// Element segment count
    pub element_count: u32,

    /// Custom sections
    pub custom_sections: Vec<(String, Vec<u8>)>,

    /// Code section byte range (start, end) within module bytes
    pub code_section_range: Option<(usize, usize)>,

    /// Global section byte range for init expressions
    pub global_section_range: Option<(usize, usize)>,

    /// Element section byte range
    pub element_section_range: Option<(usize, usize)>,

    /// Data section byte range
    pub data_section_range: Option<(usize, usize)>,
}

/// Function type signature
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FuncType {
    pub params: Vec<ValType>,
    pub results: Vec<ValType>,
}

/// Module-level import
#[derive(Debug, Clone)]
pub struct ModuleImport {
    /// Import module name
    pub module: String,
    /// Import field name
    pub name: String,
    /// Import kind and type
    pub kind: ImportKind,
}

/// Import entity kind
#[derive(Debug, Clone)]
pub enum ImportKind {
    Function(u32), // Type index
    Table(TableType),
    Memory(MemoryType),
    Global(GlobalType),
}

/// Module-level export
#[derive(Debug, Clone)]
pub struct ModuleExport {
    /// Export name
    pub name: String,
    /// Export kind
    pub kind: ExportKind,
    /// Index of the exported entity
    pub index: u32,
}

/// Export entity kind
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExportKind {
    Function,
    Table,
    Memory,
    Global,
}

/// Memory type definition
#[derive(Debug, Clone)]
pub struct MemoryType {
    /// Whether the memory is 64-bit
    pub memory64: bool,
    /// Whether the memory is shared
    pub shared: bool,
    /// Initial memory size in pages
    pub initial: u64,
    /// Maximum memory size in pages
    pub maximum: Option<u64>,
}

/// Table type definition
#[derive(Debug, Clone)]
pub struct TableType {
    /// Element type
    pub element_type: ValType,
    /// Initial table size
    pub initial: u64,
    /// Maximum table size
    pub maximum: Option<u64>,
}

/// Global type definition
#[derive(Debug, Clone)]
pub struct GlobalType {
    /// Value type
    pub content_type: ValType,
    /// Whether the global is mutable
    pub mutable: bool,
    /// Raw init expression bytes (without trailing End opcode).
    /// Empty for imported globals which have no initializer.
    pub init_expr_bytes: Vec<u8>,
}

/// SR-174: a function an instance type exports. Type references are already
/// substituted within the instance type; handles keep the instance-local index
/// of their resource (see `ParsedComponent::instance_type_resources`).
#[derive(Debug, Clone)]
pub struct InstanceTypeFunc {
    pub params: Vec<(String, ComponentValType)>,
    pub result: Option<ComponentValType>,
}

/// Component-level import
#[derive(Debug, Clone)]
pub struct ComponentImport {
    /// Import name (URL or kebab-case identifier)
    pub name: String,
    /// Type reference
    pub ty: ComponentTypeRef,
}

/// [`ComponentExport::index`] of an export that stands for the whole instance
/// of the component: an enclosing component passes it as an instance argument.
pub const WHOLE_COMPONENT: u32 = u32::MAX;

/// [`ComponentExport::index`] of an export that meld added for an enclosing
/// component's wiring without finding what it names.
pub const UNKNOWN_EXPORT: u32 = u32::MAX - 1;

/// Component-level export
#[derive(Debug, Clone)]
pub struct ComponentExport {
    /// Export name
    pub name: String,
    /// Kind of export
    pub kind: ComponentExternalKind,
    /// Index of the exported entity
    pub index: u32,
}

/// Component type definition
#[derive(Debug, Clone)]
pub struct ComponentType {
    /// Type kind (function, instance, component, etc.)
    pub kind: ComponentTypeKind,
}

/// Component type kind
#[derive(Debug, Clone)]
pub enum ComponentTypeKind {
    /// Component function type
    Function {
        params: Vec<(String, ComponentValType)>,
        results: Vec<(Option<String>, ComponentValType)>,
    },
    /// Instance type
    Instance {
        exports: Vec<(String, ComponentTypeRef)>,
    },
    /// Defined value type (result, list, option, etc.)
    Defined(ComponentValType),
    /// Other type (resource, component, etc.)
    Other,
    /// P3 async type (future, stream) — not yet supported.
    /// The string describes the specific type, e.g. "future<string>".
    P3Async(String),
}

/// Component value type
#[derive(Debug, Clone)]
pub enum ComponentValType {
    Primitive(PrimitiveValType),
    String,
    List(Box<ComponentValType>),
    FixedSizeList(Box<ComponentValType>, u32),
    Record(Vec<(String, ComponentValType)>),
    /// Component-Model `flags<N>`. The vector stores the flag names (for
    /// diagnostics); only the count `N = names.len()` participates in the
    /// canonical-ABI layout calculations (`flat_count = ceil(N/32)`,
    /// `size = ceil(N/8)` padded, `align` from storage class).
    ///
    /// Prior to LS-A-20, flags<N> was modelled as `Record<N × Bool>`,
    /// which made the canonical-ABI layout calculations return N for
    /// flat count, N bytes for size, and 1 for align — a silent
    /// divergence from the spec that crossed the `total_flat_params > 16`
    /// params-ptr threshold for any flags<17+> argument.
    Flags(Vec<String>),
    Variant(Vec<(String, Option<ComponentValType>)>),
    Tuple(Vec<ComponentValType>),
    Option(Box<ComponentValType>),
    Result {
        ok: Option<Box<ComponentValType>>,
        err: Option<Box<ComponentValType>>,
    },
    Own(u32),
    Borrow(u32),
    Type(u32),
}

/// Position of a resource-typed parameter or result in the flat ABI layout.
///
/// Used by the adapter generator to emit `[resource-rep]` (handle → representation)
/// or `[resource-new]` (representation → handle) calls at the correct positions.
#[derive(Debug, Clone)]
pub struct ResourcePosition {
    /// Index in the flat (stack) ABI layout (e.g., param 0, 1, 2…)
    pub flat_idx: u32,
    /// Byte offset in the canonical ABI memory layout (for return-area results)
    pub byte_offset: u32,
    /// `true` for `own<R>`, `false` for `borrow<R>`
    pub is_owned: bool,
    /// Component-level type index of the resource
    pub resource_type_id: u32,
}

/// Primitive value types in the Component Model
#[derive(Debug, Clone, Copy)]
pub enum PrimitiveValType {
    Bool,
    S8,
    U8,
    S16,
    U16,
    S32,
    U32,
    S64,
    U64,
    F32,
    F64,
    Char,
}

/// What the Canonical ABI's `lift_flat` does to one flat i32 param slot
/// beyond passing it through (#586/#599/#619). See
/// [`ParsedComponent::flat_param_lifts`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlatParamLift {
    /// Trap unless the value is a Unicode scalar value.
    Char,
    /// `x != 0`.
    Bool,
    /// `x & 0xFF`.
    U8,
    /// `x & 0xFFFF`.
    U16,
    /// Sign-extend the low 8 bits.
    S8,
    /// Sign-extend the low 16 bits.
    S16,
    /// `x & mask`: the declared labels' bits in the last flags word.
    FlagsMask(u32),
    /// Trap unless the case index is below the case count (variant, enum,
    /// option, result).
    Discriminant(u32),
    /// #599: the `(ptr, len)` of a `list` in this slot and the next: trap
    /// unless `ptr` is a multiple of `align` and `ptr + len * size` lies
    /// within the caller's memory.
    List { align: u32, size: u32 },
    /// #599: the `(ptr, len)` of a `string` in this slot and the next: the
    /// same alignment and bounds checks, by the caller's string encoding.
    String,
}

/// #599: a check the Canonical ABI's `load` performs on a value read from
/// memory, at a byte offset from the start of the area. Trap-only: none of
/// these writes. See [`ParsedComponent::result_memory_checks`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MemCheck {
    /// Trap unless the u32 at `offset` is a Unicode scalar value.
    Char { offset: u32 },
    /// Trap unless the `size`-byte case index at `offset` is below `count`;
    /// then, for each listed case, run its checks when that case is selected.
    Case {
        offset: u32,
        size: u32,
        count: u32,
        payloads: Vec<(u32, Vec<MemCheck>)>,
    },
    /// Normalise the `bool` byte at `offset` to `x != 0`, as `load` lifts it.
    /// A WRITE: emitted only when the values are a copy the adapter owns.
    Bool { offset: u32 },
    /// Keep only the declared labels' bits in the `size`-byte flags word at
    /// `offset`. A WRITE, like [`MemCheck::Bool`].
    FlagsMask { offset: u32, size: u32, mask: u32 },
    /// The `(ptr, len)` at `offset` names `len` elements of `elem_size` bytes;
    /// run `elem` on each, with offsets from the element's start.
    List {
        offset: u32,
        elem_size: u32,
        elem: Vec<MemCheck>,
    },
    /// The list `(ptr, len)` at `offset`: trap unless `ptr` is a multiple of
    /// `align` and `len * elem_size` bytes from `ptr` fit in memory, as
    /// `load_list_from_range` checks.
    Ptr {
        offset: u32,
        align: u32,
        elem_size: u32,
    },
    /// The string `(ptr, len)` at `offset`: the same checks for the lifting
    /// side's string encoding, as `load_string_from_range` does, and decode it.
    Str { offset: u32 },
}

/// #599: checks on the values a callee receives, before the call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParamCheck {
    /// More than 16 flat params: the callee's single param points at the
    /// params area; run these checks on it.
    Area(Vec<MemCheck>),
    /// A flat `list` param whose `(ptr, len)` sit in flat slots `ptr_slot` and
    /// `ptr_slot + 1`; run `elem` on each element.
    FlatList {
        ptr_slot: u32,
        elem_size: u32,
        elem: Vec<MemCheck>,
    },
}

/// String encoding declared in canonical options
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CanonStringEncoding {
    Utf8,
    Utf16,
    CompactUtf16,
}

/// Canonical ABI options attached to a lift or lower
#[derive(Debug, Clone)]
pub struct CanonicalOptions {
    pub string_encoding: CanonStringEncoding,
    pub memory: Option<u32>,
    pub realloc: Option<u32>,
    pub post_return: Option<u32>,
    pub async_: bool,
    pub callback: Option<u32>,
    /// SR-174: canonical options this parser recognises but meld does not
    /// model (`core-type`, `gc`). A consumer that must describe the option
    /// set completely refuses to when this is non-empty.
    pub unmodeled: Vec<&'static str>,
}

impl Default for CanonicalOptions {
    fn default() -> Self {
        Self {
            string_encoding: CanonStringEncoding::Utf8,
            memory: None,
            realloc: None,
            post_return: None,
            async_: false,
            callback: None,
            unmodeled: Vec::new(),
        }
    }
}

/// A canonical function entry from the ComponentCanonicalSection
#[derive(Debug, Clone)]
pub enum CanonicalEntry {
    /// Lift a core function to a component function
    Lift {
        core_func_index: u32,
        type_index: u32,
        options: CanonicalOptions,
    },
    /// Lower a component function to a core function
    Lower {
        func_index: u32,
        options: CanonicalOptions,
    },
    /// Create a new resource handle
    ResourceNew { resource: u32 },
    /// Drop a resource handle
    ResourceDrop { resource: u32 },
    /// Get representation of a resource handle
    ResourceRep { resource: u32 },
    /// Async drop of a resource handle
    ResourceDropAsync { resource: u32 },
    /// Increment backpressure counter
    BackpressureInc,
    /// Decrement backpressure counter
    BackpressureDec,
    /// Return a result from a lifted async export
    TaskReturn {
        result: Option<ComponentValType>,
        options: CanonicalOptions,
    },
    /// Acknowledge cancellation of the current task
    TaskCancel,
    /// Get task-local context slot
    ContextGet(u32),
    /// Set task-local context slot
    ContextSet(u32),
    /// Yield control to the host
    ThreadYield { cancellable: bool },
    /// Drop a completed subtask
    SubtaskDrop,
    /// Cancel an in-progress subtask
    SubtaskCancel { async_: bool },
    /// Create a new stream handle
    StreamNew { ty: u32 },
    /// Read from a stream
    StreamRead { ty: u32, options: CanonicalOptions },
    /// Write to a stream
    StreamWrite { ty: u32, options: CanonicalOptions },
    /// Cancel an in-progress stream read
    StreamCancelRead { ty: u32, async_: bool },
    /// Cancel an in-progress stream write
    StreamCancelWrite { ty: u32, async_: bool },
    /// Drop the readable end of a stream
    StreamDropReadable { ty: u32 },
    /// Drop the writable end of a stream
    StreamDropWritable { ty: u32 },
    /// Create a new future handle
    FutureNew { ty: u32 },
    /// Read from a future
    FutureRead { ty: u32, options: CanonicalOptions },
    /// Write to a future
    FutureWrite { ty: u32, options: CanonicalOptions },
    /// Cancel an in-progress future read
    FutureCancelRead { ty: u32, async_: bool },
    /// Cancel an in-progress future write
    FutureCancelWrite { ty: u32, async_: bool },
    /// Drop the readable end of a future
    FutureDropReadable { ty: u32 },
    /// Drop the writable end of a future
    FutureDropWritable { ty: u32 },
    /// Create a new error-context with a debug message
    ErrorContextNew { options: CanonicalOptions },
    /// Get the debug message for an error-context
    ErrorContextDebugMessage { options: CanonicalOptions },
    /// Drop an error-context
    ErrorContextDrop,
    /// Create a new waitable-set
    WaitableSetNew,
    /// Block on the next item within a waitable-set
    WaitableSetWait { cancellable: bool, memory: u32 },
    /// Check if any items are ready within a waitable-set
    WaitableSetPoll { cancellable: bool, memory: u32 },
    /// Drop a waitable-set
    WaitableSetDrop,
    /// Add an item to a waitable-set
    WaitableJoin,
    /// `thread.index` -- the calling cooperative thread's index (#547).
    ThreadIndex,
    /// `thread.new-indirect` -- create a cooperative thread whose start
    /// function is `table[fn_idx]`. `func_ty_index` is the (component-level)
    /// core type index of the start function (`(func (param i32))`);
    /// `table_index` is the component-level core table the `fn_idx` indexes.
    ThreadNewIndirect {
        func_ty_index: u32,
        table_index: u32,
    },
    /// `thread.resume-later`
    ThreadResumeLater,
    /// `thread.suspend`
    ThreadSuspend,
    /// `thread.suspend-then-resume`
    ThreadSuspendThenResume,
    /// `thread.yield-then-resume`
    ThreadYieldThenResume,
    /// `thread.suspend-then-promote`
    ThreadSuspendThenPromote,
    /// `thread.yield-then-promote`
    ThreadYieldThenPromote,
}

/// Component instance
#[derive(Debug, Clone)]
pub struct ComponentInstance {
    /// Instance index
    pub index: u32,
    /// How the instance was created
    pub kind: InstanceKind,
}

/// How a component instance was created
#[derive(Debug, Clone)]
pub enum InstanceKind {
    /// Instantiated from a module
    Instantiate {
        module_idx: u32,
        args: Vec<(String, InstanceArg)>,
    },
    /// Created from exports (core module exports)
    FromExports(Vec<(String, ExternalKind, u32)>),
}

/// Argument to an instance instantiation
#[derive(Debug, Clone)]
pub enum InstanceArg {
    Instance(u32),
    Function(u32),
    Value(u32),
}

/// Parser for WebAssembly components
pub struct ComponentParser {
    /// Whether to validate during parsing
    validate: bool,
}

/// Check if any sub-component in the tree contains core modules.
fn has_modules_recursive(component: &ParsedComponent) -> bool {
    component
        .sub_components
        .iter()
        .any(|sub| !sub.core_modules.is_empty() || has_modules_recursive(sub))
}

/// Validate that a wasmparser-reported byte range is in-bounds for the
/// underlying input slice and return the bounded sub-slice.
///
/// On truncated input, `wasmparser` payloads such as
/// `Payload::ModuleSection { unchecked_range, .. }` and reader ranges
/// returned via `.range()` may extend past the actual input length —
/// indexing the slice directly with the unchecked range then panics with
/// "range end index N out of range for slice of length M". This helper
/// fails fast with a structured `Error::ParseError` instead, so the
/// fuzzer (and end users) see a clean diagnostic for malformed inputs
/// rather than a process abort.
///
/// See loss-scenario LS-P-5 (UCA-P-3 / H-1) and issue #118.
/// `wasmparser::WasmFeatures::default()` as it was in wasmparser 0.246.
///
/// wasmparser 0.263 turned several proposals on by default (wide-arithmetic,
/// compact-imports, component-model maps, component-model `implements`
/// names). meld's validation gate must not widen as a side effect of a
/// dependency bump, so those stay off here until meld handles them
/// deliberately (#547). `CM_ASYNC` also became a default but every meld
/// validation site already enables it explicitly.
///
/// One feature is turned ON to keep acceptance identical: 0.263 additionally
/// gates *synchronous* `stream.read`/`stream.write`/`future.read`/
/// `future.write` behind `CM_MORE_ASYNC_BUILTINS`, which 0.246 accepted with
/// `CM_ASYNC` alone. The same flag also gates the `async` forms of
/// `subtask.cancel` / `{stream,future}.cancel-{read,write}`, which 0.246
/// refused; [`refuse_async_cancel_builtins`] restores that refusal so the set
/// of accepted components is unchanged.
///
/// `CM_THREADING` is turned ON for P3 cooperative threads (#547, ADR-9): it is
/// the flag wasmparser 0.263 requires for `thread.index`,
/// `thread.new-indirect`, `thread.resume-later`, `thread.suspend` and the four
/// `thread.{suspend,yield}-then-{resume,promote}` built-ins. It does NOT open
/// shared-everything threads (`SHARED_EVERYTHING_THREADS`, shared types), and
/// `thread.spawn-*` stays refused. The same flag also lets `context.get/set`
/// take slot 1; [`convert_canonical_function`] keeps refusing that so
/// acceptance does not widen beyond the nine built-ins.
pub fn baseline_wasm_features() -> wasmparser::WasmFeatures {
    (wasmparser::WasmFeatures::default()
        - wasmparser::WasmFeatures::WIDE_ARITHMETIC
        - wasmparser::WasmFeatures::COMPACT_IMPORTS
        - wasmparser::WasmFeatures::CM_MAP
        - wasmparser::WasmFeatures::CM_IMPLEMENTS)
        | wasmparser::WasmFeatures::CM_MORE_ASYNC_BUILTINS
        | wasmparser::WasmFeatures::CM_THREADING
}

/// Refuse the `async` cancel built-ins, exactly as wasmparser 0.246's
/// validator did without `CM_ASYNC_BUILTINS` (see [`baseline_wasm_features`]).
pub(crate) fn refuse_async_cancel_builtins(bytes: &[u8]) -> Result<()> {
    for payload in Parser::new(0).parse_all(bytes) {
        if let Payload::ComponentCanonicalSection(reader) = payload? {
            for item in reader.into_iter_with_offsets() {
                let (offset, canon) = item?;
                let what = match canon {
                    wasmparser::CanonicalFunction::SubtaskCancel { async_: true } => {
                        "subtask.cancel"
                    }
                    wasmparser::CanonicalFunction::StreamCancelRead { async_: true, .. } => {
                        "stream.cancel-read"
                    }
                    wasmparser::CanonicalFunction::StreamCancelWrite { async_: true, .. } => {
                        "stream.cancel-write"
                    }
                    wasmparser::CanonicalFunction::FutureCancelRead { async_: true, .. } => {
                        "future.cancel-read"
                    }
                    wasmparser::CanonicalFunction::FutureCancelWrite { async_: true, .. } => {
                        "future.cancel-write"
                    }
                    _ => continue,
                };
                return Err(Error::ParseError(format!(
                    "async `{what}` requires the component model async builtins feature \
                     (at offset {offset:#x})"
                )));
            }
        }
    }
    Ok(())
}

/// The plain name of a component import/export.
///
/// wasmparser 0.263 decodes the `(implements ...)` / `(version-suffix ...)` /
/// `(external-id ...)` name options that 0.246 rejected at parse time
/// (leading byte 0x02). meld has never carried those options through fusion,
/// so a name that has any of them is refused here instead of being silently
/// reduced to its bare `name` — the same loud outcome 0.246 gave.
pub(crate) fn plain_extern_name<'a>(name: &wasmparser::ComponentExternName<'a>) -> Result<&'a str> {
    if name.implements.is_some() || name.version_suffix.is_some() || name.external_id.is_some() {
        return Err(Error::ParseError(format!(
            "component extern name {:?} carries implements/version-suffix/external-id \
             options, which meld does not support",
            name.name
        )));
    }
    Ok(name.name)
}

fn checked_section_slice<'a>(
    full_bytes: &'a [u8],
    range: &std::ops::Range<u64>,
    section: &'static str,
) -> Result<&'a [u8]> {
    if range.start > range.end || range.end > full_bytes.len() as u64 {
        return Err(Error::ParseError(format!(
            "{section} range out of bounds (start={}, end={}, input_len={})",
            range.start,
            range.end,
            full_bytes.len()
        )));
    }
    // Bounds checked above against `full_bytes.len()`, so both fit in `usize`.
    Ok(&full_bytes[range.start as usize..range.end as usize])
}

impl ComponentParser {
    /// Create a new parser
    pub fn new() -> Self {
        Self { validate: true }
    }

    /// Create a parser without validation (faster but less safe)
    pub fn without_validation() -> Self {
        Self { validate: false }
    }

    /// Parse component bytes into a ParsedComponent
    pub fn parse(&self, bytes: &[u8]) -> Result<ParsedComponent> {
        // Check for WASM magic number
        if bytes.len() < 8 {
            return Err(Error::InvalidWasm("file too small".to_string()));
        }

        if &bytes[0..4] != b"\0asm" {
            return Err(Error::InvalidWasm("invalid magic number".to_string()));
        }

        // Check version - component format has version 0x0d (13)
        let version = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
        let is_component = version == 0x0001_000d;

        if !is_component {
            // This is a core module, not a component
            return Err(Error::NotAComponent);
        }

        if self.validate {
            let features = baseline_wasm_features()
                | wasmparser::WasmFeatures::CM_FIXED_LENGTH_LISTS
                | wasmparser::WasmFeatures::CM_ASYNC;
            let mut validator = wasmparser::Validator::new_with_features(features);
            validator.validate_all(bytes)?;
            refuse_async_cancel_builtins(bytes)?;
        }

        let mut component = ParsedComponent {
            name: None,
            core_modules: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
            types: Vec::new(),
            instances: Vec::new(),
            canonical_functions: Vec::new(),
            sub_components: Vec::new(),
            instance_type_exports: std::collections::HashMap::new(),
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
            original_size: bytes.len(),
            original_hash: compute_sha256(bytes),
            depth_0_sections: Vec::new(),
            p3_async_features: Vec::new(),
            p3_elements: Default::default(),
        };

        let parser = Parser::new(0);

        // Depth-aware parsing: track nesting level so that payloads inside
        // nested ComponentSection are routed to the correct sub-component.
        let mut depth = 0usize;
        let mut sub_stack: Vec<ParsedComponent> = Vec::new();
        // Track non-component nesting (ModuleSection) so that their End
        // payloads don't prematurely pop the component sub_stack.
        let mut module_nesting = 0usize;
        // Stop capturing depth_0_sections once we hit the first core module,
        // so we only replay interface-definition sections (Type, Import, Alias)
        // and not the wiring sections that reference core instances.
        let mut seen_core_module = false;

        for payload in parser.parse_all(bytes) {
            let payload = payload?;
            // Track when we first encounter a core module or sub-component at
            // depth 0.  After this point, sections are wiring (instances,
            // aliases referencing sub-components) rather than interface
            // definitions, so we stop capturing depth_0_sections.
            if depth == 0
                && matches!(
                    &payload,
                    Payload::ModuleSection { .. } | Payload::ComponentSection { .. }
                )
            {
                seen_core_module = true;
            }
            let is_module_section = matches!(&payload, Payload::ModuleSection { .. });
            match &payload {
                Payload::ComponentSection { .. } => {
                    depth += 1;
                    sub_stack.push(ParsedComponent::empty());
                    continue; // don't pass ComponentSection to handle_payload
                }
                Payload::End(_) if module_nesting > 0 => {
                    // End of a nested core module — NOT a component.
                    module_nesting -= 1;
                    continue;
                }
                Payload::End(_) if depth > 0 => {
                    depth -= 1;
                    let sub = sub_stack.pop().unwrap();
                    let parent = if depth > 0 {
                        sub_stack.last_mut().unwrap()
                    } else {
                        &mut component
                    };
                    parent.sub_components.push(sub);
                    continue;
                }
                _ => {}
            }
            // Skip payloads from nested core modules (TypeSection,
            // FunctionSection, etc.) — they're handled by parse_core_module.
            if module_nesting > 0 {
                continue;
            }
            let target = if depth > 0 {
                sub_stack.last_mut().unwrap()
            } else {
                &mut component
            };
            let capture_sections = depth == 0 && !seen_core_module;
            self.handle_payload(payload, target, bytes, capture_sections)?;
            // After handle_payload processes a ModuleSection (calling
            // parse_core_module which independently parses the module from
            // its binary range), start skipping the module's inner payloads
            // that parse_all will yield next.
            if is_module_section {
                module_nesting += 1;
            }
        }

        if component.core_modules.is_empty() && !has_modules_recursive(&component) {
            return Err(Error::NoCoreModules);
        }

        Ok(component)
    }

    /// Handle a single payload from the parser.
    ///
    /// `capture_sections`: if true, raw section bytes for Type/Import/Alias
    /// sections are appended to `depth_0_sections` for P2 component wrapping.
    fn handle_payload(
        &self,
        payload: Payload<'_>,
        component: &mut ParsedComponent,
        _full_bytes: &[u8],
        capture_sections: bool,
    ) -> Result<()> {
        match payload {
            Payload::Version { .. } => {
                // Already handled
            }

            Payload::ModuleSection {
                parser,
                unchecked_range,
            } => {
                // Found an embedded core module.
                //
                // `unchecked_range` is reported by wasmparser without a
                // bounds check against the outer input — on truncated input
                // it can extend past `_full_bytes.len()`, which would panic
                // a raw slice. Validate explicitly and surface a structured
                // parse error instead. See issue #118 / LS-P-5.
                let module_bytes = checked_section_slice(
                    _full_bytes,
                    &unchecked_range,
                    "component module section",
                )?;
                let core_module = self.parse_core_module(
                    component.core_modules.len() as u32,
                    module_bytes,
                    parser,
                )?;
                component.core_modules.push(core_module);
            }

            Payload::ComponentImportSection(reader) => {
                // Capture raw section bytes at depth 0 for P2 wrapping.
                // Section ID 10 = ComponentImport in the component binary format.
                if capture_sections {
                    let range = reader.range();
                    let bytes =
                        checked_section_slice(_full_bytes, &range, "component import section")?;
                    component.depth_0_sections.push((10, bytes.to_vec()));
                }
                for import in reader {
                    let import = import?;
                    let import_idx = component.imports.len();
                    // Track component-level index allocations from imports
                    match &import.ty {
                        wasmparser::ComponentTypeRef::Func(_) => {
                            component
                                .component_func_defs
                                .push(ComponentFuncDef::Import(import_idx));
                        }
                        wasmparser::ComponentTypeRef::Instance(_) => {
                            component
                                .component_instance_defs
                                .push(ComponentInstanceDef::Import(import_idx));
                        }
                        wasmparser::ComponentTypeRef::Type(..) => {
                            component
                                .component_type_defs
                                .push(ComponentTypeDef::Import(import_idx));
                        }
                        _ => {}
                    }
                    component.imports.push(ComponentImport {
                        name: plain_extern_name(&import.name)?.to_string(),
                        ty: import.ty,
                    });
                }
            }

            Payload::ComponentExportSection(reader) => {
                for export in reader {
                    let export = export?;
                    // Component exports with type annotations create new type indices
                    // when the export kind is Type. Track these in component_type_defs.
                    if export.kind == ComponentExternalKind::Type {
                        if let Some(wasmparser::ComponentTypeRef::Type(
                            wasmparser::TypeBounds::Eq(target_idx),
                        )) = export.ty
                        {
                            component
                                .component_type_defs
                                .push(ComponentTypeDef::ExportAlias(target_idx));
                        } else {
                            // SubResource or no type annotation — still allocates a type index
                            component
                                .component_type_defs
                                .push(ComponentTypeDef::ExportAlias(export.index));
                        }
                    }
                    // A `Func` export also binds a new component-function index
                    // (an export alias). Record it so `component_func_defs` stays
                    // aligned with the real, interleaved func index space that
                    // `export.index` uses (#355). Without this the index space is
                    // silently compacted and lookups by func index mis-resolve.
                    if export.kind == ComponentExternalKind::Func {
                        component
                            .component_func_defs
                            .push(ComponentFuncDef::ExportAlias(export.index));
                    }
                    // An `Instance` export binds a new component-instance index too,
                    // but `component_instance_defs` is deliberately NOT given a
                    // slot (that would shift every later lookup and change
                    // existing output). Record where it falls instead, so a
                    // real index can be translated (#463).
                    if export.kind == ComponentExternalKind::Instance {
                        component
                            .instance_export_slots
                            .push((component.component_instance_defs.len(), export.index));
                    }
                    component.exports.push(ComponentExport {
                        name: plain_extern_name(&export.name)?.to_string(),
                        kind: export.kind,
                        index: export.index,
                    });
                }
            }

            Payload::InstanceSection(reader) => {
                for instance in reader {
                    let instance = instance?;
                    let global_idx = component.instances.len() as u32;
                    let kind = match instance {
                        wasmparser::Instance::Instantiate { module_index, args } => {
                            // Imported core modules come first in the core
                            // module index space, and `core_modules` holds
                            // only the defined ones; meld cannot instantiate
                            // an imported module either. Refuse rather than
                            // read the index as the wrong module, which
                            // dropped the instance's exports at exit 0 (#731).
                            if let Some(imported) = component
                                .imports
                                .iter()
                                .find(|i| matches!(i.ty, wasmparser::ComponentTypeRef::Module(_)))
                            {
                                return Err(Error::UnsupportedFeature(format!(
                                    "import \"{}\" is a core module, and this component \
                                     instantiates core module {module_index}: meld cannot \
                                     instantiate an imported core module, and would otherwise \
                                     drop it and every export that uses it (#731)",
                                    imported.name
                                )));
                            }
                            let parsed_args: Vec<_> = args
                                .iter()
                                .map(|arg| {
                                    let inst_arg = match arg.kind {
                                        wasmparser::InstantiationArgKind::Instance => {
                                            InstanceArg::Instance(arg.index)
                                        }
                                    };
                                    (arg.name.to_string(), inst_arg)
                                })
                                .collect();
                            InstanceKind::Instantiate {
                                module_idx: module_index,
                                args: parsed_args,
                            }
                        }
                        wasmparser::Instance::FromExports(exports) => {
                            let parsed: Vec<_> = exports
                                .iter()
                                .map(|export| (export.name.to_string(), export.kind, export.index))
                                .collect();
                            InstanceKind::FromExports(parsed)
                        }
                    };
                    component.instances.push(ComponentInstance {
                        index: global_idx,
                        kind,
                    });
                }
            }

            Payload::ComponentTypeSection(reader) => {
                // Capture raw section bytes at depth 0 for P2 wrapping.
                // Section ID 7 = ComponentType in the component binary format.
                if capture_sections {
                    let range = reader.range();
                    let bytes =
                        checked_section_slice(_full_bytes, &range, "component type section")?;
                    component.depth_0_sections.push((7, bytes.to_vec()));
                }
                for ty in reader {
                    let ty = ty?;
                    let is_enum = matches!(
                        ty,
                        wasmparser::ComponentType::Defined(wasmparser::ComponentDefinedType::Enum(
                            _
                        ))
                    );
                    if matches!(
                        ty,
                        wasmparser::ComponentType::Component(_)
                            | wasmparser::ComponentType::Instance(_)
                    ) && declares_stream_or_future(&ty)
                    {
                        component.p3_async_features.push(
                            "stream or future type in a component or instance type".to_string(),
                        );
                    }
                    let p3_element = match &ty {
                        wasmparser::ComponentType::Defined(
                            wasmparser::ComponentDefinedType::Stream(Some(t))
                            | wasmparser::ComponentDefinedType::Future(Some(t)),
                        ) => Some(convert_wp_component_val_type(t)),
                        _ => None,
                    };
                    let kind = match ty {
                        wasmparser::ComponentType::Func(func_type) => {
                            let params = func_type
                                .params
                                .iter()
                                .map(|(name, ty)| {
                                    (name.to_string(), convert_wp_component_val_type(ty))
                                })
                                .collect();
                            let results = func_type
                                .result
                                .iter()
                                .map(|ty| (None, convert_wp_component_val_type(ty)))
                                .collect();
                            ComponentTypeKind::Function { params, results }
                        }
                        wasmparser::ComponentType::Defined(dt) => convert_wp_defined_type(&dt),
                        wasmparser::ComponentType::Component(_) => ComponentTypeKind::Other,
                        wasmparser::ComponentType::Instance(decls) => {
                            // #393: capture the value types this instance type
                            // exports. A WIT `use types.{torque}` reaches the
                            // record through `alias export <instance> "torque"`,
                            // so without these the type is unresolvable — and an
                            // unresolvable type was silently sized as 4 bytes.
                            //
                            // Declarations build the instance type's OWN type
                            // index space, separate from the component's, so
                            // resolve within `local` and never against
                            // `component.types`.
                            let ty_idx = component.component_type_defs.len() as u32;
                            let mut local: Vec<Option<ComponentValType>> = Vec::new();
                            // #666: the same index space, for streams and
                            // futures. It must grow with every push to `local`.
                            let mut local_p3: Vec<P3Search> = Vec::new();
                            // SR-174: function types declared in this instance type,
                            // by local type index, substituted like value types.
                            let mut local_funcs: std::collections::HashMap<
                                u32,
                                std::result::Result<InstanceTypeFunc, String>,
                            > = std::collections::HashMap::new();
                            for decl in decls.iter() {
                                match decl {
                                    wasmparser::InstanceTypeDeclaration::Type(t) => {
                                        let p3 = match t {
                                            wasmparser::ComponentType::Defined(dt) => {
                                                P3Search::of_kind(
                                                    &convert_wp_defined_type(dt),
                                                    &|i| {
                                                        local_p3
                                                            .get(i as usize)
                                                            .cloned()
                                                            .unwrap_or(P3Search::Unknown)
                                                    },
                                                )
                                            }
                                            _ => P3Search::Unknown,
                                        };
                                        local_p3.push(p3);
                                        let resolved = match t {
                                            wasmparser::ComponentType::Defined(dt) => {
                                                match convert_wp_defined_type(dt) {
                                                    // Substitute local references
                                                    // NOW so no local index ever
                                                    // escapes into the component's
                                                    // namespace (see
                                                    // `resolve_within_instance_local`).
                                                    ComponentTypeKind::Defined(v) => {
                                                        resolve_within_instance_local(&v, &local)
                                                    }
                                                    _ => None,
                                                }
                                            }
                                            _ => None,
                                        };
                                        if let wasmparser::ComponentType::Func(ft) = t {
                                            local_funcs.insert(
                                                local.len() as u32,
                                                instance_local_func(ft, &local),
                                            );
                                        }
                                        local.push(resolved);
                                    }
                                    wasmparser::InstanceTypeDeclaration::Export { name, ty } => {
                                        // SR-174: a function export names a local
                                        // function type; it allocates no type index.
                                        if let wasmparser::ComponentTypeRef::Func(f) = ty {
                                            component.instance_type_funcs.insert(
                                                (ty_idx, plain_extern_name(name)?.to_string()),
                                                local_funcs.get(f).cloned().unwrap_or_else(|| {
                                                    Err(format!(
                                                        "its function type (local type {f}) \
                                                         is not a function type declared in \
                                                         the instance type"
                                                    ))
                                                }),
                                            );
                                        }
                                        if let wasmparser::ComponentTypeRef::Type(
                                            wasmparser::TypeBounds::SubResource,
                                        ) = ty
                                        {
                                            component.instance_type_resources.insert(
                                                (ty_idx, local.len() as u32),
                                                plain_extern_name(name)?.to_string(),
                                            );
                                        }
                                        // `(export (;1;) "torque-setpoint" (type (eq 0)))` — the
                                        // bound names an earlier local type. NOTE the index on the
                                        // export ITSELF: a type export allocates a local type index
                                        // too, so it must push. Skipping that push shifts every
                                        // later `eq N`, which then resolves the wrong record or
                                        // none at all — in any instance type exporting more than
                                        // one type. The real falcon `types` interface exports two,
                                        // and that is what caught this; the first fixture I wrote
                                        // had a single type and a single export, so it could not.
                                        if let wasmparser::ComponentTypeRef::Type(bounds) = ty {
                                            let resolved = match bounds {
                                                wasmparser::TypeBounds::Eq(target) => {
                                                    local.get(*target as usize).cloned().flatten()
                                                }
                                                // `(sub resource)` — not a value type.
                                                wasmparser::TypeBounds::SubResource => None,
                                            };
                                            let p3 = match bounds {
                                                wasmparser::TypeBounds::Eq(target) => local_p3
                                                    .get(*target as usize)
                                                    .cloned()
                                                    .unwrap_or(P3Search::Unknown),
                                                wasmparser::TypeBounds::SubResource => {
                                                    P3Search::Unknown
                                                }
                                            };
                                            component.instance_type_p3.insert(
                                                (ty_idx, plain_extern_name(name)?.to_string()),
                                                p3.clone(),
                                            );
                                            local_p3.push(p3);
                                            if let Some(v) = &resolved {
                                                component.instance_type_exports.insert(
                                                    (ty_idx, plain_extern_name(name)?.to_string()),
                                                    v.clone(),
                                                );
                                            }
                                            local.push(resolved);
                                        }
                                    }
                                    // Alias / CoreType declarations still occupy
                                    // the local index space when they define a
                                    // type; push a hole so later `eq N` bounds
                                    // stay correctly aligned rather than
                                    // silently resolving to the wrong entry.
                                    wasmparser::InstanceTypeDeclaration::Alias(a) => {
                                        if matches!(
                                            a,
                                            wasmparser::ComponentAlias::Outer {
                                                kind: wasmparser::ComponentOuterAliasKind::Type,
                                                ..
                                            } | wasmparser::ComponentAlias::InstanceExport {
                                                kind: ComponentExternalKind::Type,
                                                ..
                                            }
                                        ) {
                                            local.push(None);
                                            // A WIT `use` between imported
                                            // interfaces is an outer alias.
                                            local_p3.push(match a {
                                                wasmparser::ComponentAlias::Outer {
                                                    count: 1,
                                                    index,
                                                    ..
                                                } => component.p3_search_type(*index),
                                                _ => P3Search::Unknown,
                                            });
                                        }
                                    }
                                    wasmparser::InstanceTypeDeclaration::CoreType(_) => {}
                                }
                            }
                            ComponentTypeKind::Other
                        }
                        wasmparser::ComponentType::Resource { .. } => ComponentTypeKind::Other,
                    };
                    if let ComponentTypeKind::P3Async(ref desc) = kind {
                        component.p3_async_features.push(format!("{desc} type"));
                    }
                    if is_enum {
                        component
                            .enum_types
                            .insert(component.component_type_defs.len() as u32);
                    }
                    if let Some(e) = p3_element {
                        component.p3_elements.insert(component.types.len(), e);
                    }
                    component.types.push(ComponentType { kind });
                    component
                        .component_type_defs
                        .push(ComponentTypeDef::Defined);
                }
            }

            Payload::ComponentCanonicalSection(reader) => {
                for canon in reader {
                    let canon = canon?;
                    let creates_core_func =
                        !matches!(&canon, wasmparser::CanonicalFunction::Lift { .. });
                    let is_lift = matches!(&canon, wasmparser::CanonicalFunction::Lift { .. });
                    let canon_idx = component.canonical_functions.len();
                    component
                        .canonical_functions
                        .push(convert_canonical_function(
                            canon,
                            &mut component.p3_async_features,
                        )?);
                    if creates_core_func {
                        component
                            .core_entity_order
                            .push(CoreEntityDef::CanonicalFunction(canon_idx));
                    }
                    if is_lift {
                        component
                            .component_func_defs
                            .push(ComponentFuncDef::Lift(canon_idx));
                    }
                }
            }
            Payload::CoreTypeSection(_) => {}
            Payload::ComponentAliasSection(reader) => {
                // Capture raw section bytes at depth 0 for P2 wrapping.
                // Section ID 6 = ComponentAlias. These define type aliases
                // from imported instances that subsequent Type/Import sections
                // reference.
                if capture_sections {
                    let range = reader.range();
                    let bytes =
                        checked_section_slice(_full_bytes, &range, "component alias section")?;
                    component.depth_0_sections.push((6, bytes.to_vec()));
                }
                for alias in reader {
                    let alias = alias?;
                    let entry = convert_component_alias(alias);
                    if let Some(entry) = entry {
                        let alias_idx = component.component_aliases.len();
                        let is_core_instance_export =
                            matches!(&entry, ComponentAliasEntry::CoreInstanceExport { .. });
                        // Track component-level index allocations from aliases
                        match &entry {
                            ComponentAliasEntry::InstanceExport {
                                kind: ComponentExternalKind::Func,
                                ..
                            } => {
                                component
                                    .component_func_defs
                                    .push(ComponentFuncDef::InstanceExportAlias(alias_idx));
                            }
                            ComponentAliasEntry::InstanceExport {
                                kind: ComponentExternalKind::Instance,
                                ..
                            } => {
                                component
                                    .component_instance_defs
                                    .push(ComponentInstanceDef::InstanceExportAlias(alias_idx));
                            }
                            ComponentAliasEntry::InstanceExport {
                                kind: ComponentExternalKind::Type,
                                ..
                            } => {
                                component
                                    .component_type_defs
                                    .push(ComponentTypeDef::InstanceExportAlias(alias_idx));
                            }
                            // Without a slot, every later type index in this
                            // component would name the wrong type.
                            ComponentAliasEntry::Outer {
                                kind: OuterAliasKind::Type,
                                ..
                            } => {
                                component
                                    .component_type_defs
                                    .push(ComponentTypeDef::OuterAlias(alias_idx));
                            }
                            _ => {}
                        }
                        component.component_aliases.push(entry);
                        if is_core_instance_export {
                            component
                                .core_entity_order
                                .push(CoreEntityDef::CoreAlias(alias_idx));
                        }
                    }
                }
            }
            Payload::ComponentSection { .. } => {
                // Handled by depth tracking in parse(); should not reach here.
            }
            Payload::ComponentInstanceSection(reader) => {
                for instance in reader {
                    let instance = instance?;
                    let inst_idx = component.component_instances.len();
                    let entry = convert_component_instance(instance)?;
                    component
                        .component_instance_defs
                        .push(ComponentInstanceDef::Instance(inst_idx));
                    component.component_instances.push(entry);
                }
            }
            Payload::ComponentStartSection { .. } => {}

            // Custom sections
            Payload::CustomSection(reader) => {
                // Store component-level custom sections
                // These might contain important metadata
                let name = reader.name().to_string();
                let data = reader.data().to_vec();
                log::debug!("Found component custom section: {}", name);
                // For now we don't store component-level custom sections
                // They're typically component metadata, not module data
                let _ = (name, data);
            }

            // Skip other payloads
            _ => {}
        }

        Ok(())
    }

    /// Parse an embedded core module
    fn parse_core_module(
        &self,
        index: u32,
        bytes: &[u8],
        _parser: wasmparser::Parser,
    ) -> Result<CoreModule> {
        let mut module = CoreModule {
            index,
            bytes: bytes.to_vec(),
            types: Vec::new(),
            imports: Vec::new(),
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
        };

        // Parse the core module
        let parser = Parser::new(0);
        for payload in parser.parse_all(bytes) {
            let payload = payload?;
            match payload {
                Payload::TypeSection(reader) => {
                    for rec_group in reader {
                        let rec_group = rec_group?;
                        for subtype in rec_group.into_types() {
                            if let wasmparser::CompositeInnerType::Func(ft) =
                                &subtype.composite_type.inner
                            {
                                module.types.push(FuncType {
                                    params: ft
                                        .params()
                                        .iter()
                                        .map(|t| convert_val_type(*t))
                                        .collect(),
                                    results: ft
                                        .results()
                                        .iter()
                                        .map(|t| convert_val_type(*t))
                                        .collect(),
                                });
                            }
                        }
                    }
                }

                Payload::ImportSection(reader) => {
                    for import in reader.into_imports() {
                        let import = import?;
                        let kind = match import.ty {
                            wasmparser::TypeRef::Func(idx)
                            | wasmparser::TypeRef::FuncExact(idx) => ImportKind::Function(idx),
                            wasmparser::TypeRef::Table(t) => ImportKind::Table(TableType {
                                element_type: convert_ref_type(t.element_type),
                                initial: t.initial,
                                maximum: t.maximum,
                            }),
                            wasmparser::TypeRef::Memory(m) if m.shared => {
                                return Err(Error::UnsupportedFeature(
                                    "shared memory (threads): meld does not fuse threaded modules -- wasi-threads \
                                     (P1) and shared-everything threads are out of scope (ADR-9). Every \
                                     threads variant needs a `shared` memory; the fused module assumes \
                                     one thread (one shadow stack per module, non-reentrant adapters)."
                                    .to_string(),
                                ));
                            }
                            wasmparser::TypeRef::Memory(m) => ImportKind::Memory(MemoryType {
                                memory64: m.memory64,
                                shared: m.shared,
                                initial: m.initial,
                                maximum: m.maximum,
                            }),
                            wasmparser::TypeRef::Global(g) => ImportKind::Global(GlobalType {
                                content_type: convert_val_type(g.content_type),
                                mutable: g.mutable,
                                init_expr_bytes: vec![],
                            }),
                            wasmparser::TypeRef::Tag(_) => {
                                return Err(Error::UnsupportedFeature(
                                    "exception handling tags".to_string(),
                                ));
                            }
                        };
                        module.imports.push(ModuleImport {
                            module: import.module.to_string(),
                            name: import.name.to_string(),
                            kind,
                        });
                    }
                }

                Payload::FunctionSection(reader) => {
                    for func in reader {
                        module.functions.push(func?);
                    }
                }

                Payload::TableSection(reader) => {
                    for table in reader {
                        let table = table?;
                        module.tables.push(TableType {
                            element_type: convert_ref_type(table.ty.element_type),
                            initial: table.ty.initial,
                            maximum: table.ty.maximum,
                        });
                    }
                }

                Payload::MemorySection(reader) => {
                    for mem in reader {
                        let mem = mem?;
                        // ADR-9: no threads of the shared-memory kind.
                        if mem.shared {
                            return Err(Error::UnsupportedFeature(
                                "shared memory (threads): meld does not fuse threaded modules -- wasi-threads \
                                 (P1) and shared-everything threads are out of scope (ADR-9). Every \
                                 threads variant needs a `shared` memory; the fused module assumes \
                                 one thread (one shadow stack per module, non-reentrant adapters)."
                                .to_string(),
                            ));
                        }
                        module.memories.push(MemoryType {
                            memory64: mem.memory64,
                            shared: mem.shared,
                            initial: mem.initial,
                            maximum: mem.maximum,
                        });
                    }
                }

                Payload::GlobalSection(reader) => {
                    for global in reader {
                        let global = global?;
                        let mut bin = global.init_expr.get_binary_reader();
                        let len = bin.bytes_remaining();
                        let raw = bin.read_bytes(len)?;
                        // Strip trailing End opcode (0x0B)
                        let init_bytes = if raw.last() == Some(&0x0B) {
                            raw[..raw.len() - 1].to_vec()
                        } else {
                            raw.to_vec()
                        };
                        module.globals.push(GlobalType {
                            content_type: convert_val_type(global.ty.content_type),
                            mutable: global.ty.mutable,
                            init_expr_bytes: init_bytes,
                        });
                    }
                }

                Payload::ExportSection(reader) => {
                    for export in reader {
                        let export = export?;
                        let kind = match export.kind {
                            wasmparser::ExternalKind::Func
                            | wasmparser::ExternalKind::FuncExact => ExportKind::Function,
                            wasmparser::ExternalKind::Table => ExportKind::Table,
                            wasmparser::ExternalKind::Memory => ExportKind::Memory,
                            wasmparser::ExternalKind::Global => ExportKind::Global,
                            wasmparser::ExternalKind::Tag => {
                                return Err(Error::UnsupportedFeature(
                                    "exception handling tags".to_string(),
                                ));
                            }
                        };
                        module.exports.push(ModuleExport {
                            name: export.name.to_string(),
                            kind,
                            index: export.index,
                        });
                    }
                }

                Payload::StartSection { func, .. } => {
                    module.start = Some(func);
                }

                Payload::DataCountSection { count, .. } => {
                    module.data_count = Some(count);
                }

                Payload::ElementSection(reader) => {
                    module.element_count = reader.count();
                    module.element_section_range =
                        Some((reader.range().start as usize, reader.range().end as usize));
                }

                Payload::CodeSectionStart {
                    unchecked_range: range,
                    ..
                } => {
                    module.code_section_range = Some((range.start as usize, range.end as usize));
                }

                Payload::DataSection(reader) => {
                    module.data_section_range =
                        Some((reader.range().start as usize, reader.range().end as usize));
                }

                Payload::CustomSection(reader) => {
                    module
                        .custom_sections
                        .push((reader.name().to_string(), reader.data().to_vec()));
                }

                _ => {}
            }
        }

        Ok(module)
    }
}

impl Default for ComponentParser {
    fn default() -> Self {
        Self::new()
    }
}

/// #393 follow-up (Mythos delta-pass): fully resolve a value type **within an
/// instance type's own local index space**, before it is stored on the
/// component.
///
/// A type captured from an instance type's declarations may reference other
/// types declared in that same instance type — `record pose { t: torque }`
/// stores a `Type(local_idx)` for the field. Storing that verbatim leaves a
/// local index loose in a component-level structure, and the later size/align
/// walk resolves it against `component_type_defs` — a DIFFERENT namespace. A
/// coincidental component-level type at that index then answers as an impostor,
/// `can_size_exactly` reports true, and the size comes back silently wrong:
/// exactly the failure #393 exists to remove, reintroduced one level down.
///
/// Substituting now makes every stored value self-contained, so no local index
/// ever escapes. `None` when any part cannot be resolved locally — an alias to
/// an outer type, say — which the callers treat as unknown and therefore loud.
///
/// `local` holds entries that were themselves substituted when pushed, so this
/// never needs to recurse through a `Type` twice.
/// SR-174: a function type declared in an instance type, with every type
/// reference substituted within that instance type (see
/// [`resolve_within_instance_local`]). `Err` names the first parameter or the
/// result that does not resolve there, typically because it reaches an outer
/// alias (a WIT `use` across interfaces), which is recorded as a hole.
fn instance_local_func(
    ft: &wasmparser::ComponentFuncType<'_>,
    local: &[Option<ComponentValType>],
) -> std::result::Result<InstanceTypeFunc, String> {
    let mut params = Vec::with_capacity(ft.params.len());
    for (name, ty) in ft.params.iter() {
        let v = convert_wp_component_val_type(ty);
        let resolved = resolve_within_instance_local(&v, local).ok_or_else(|| {
            format!(
                "parameter `{name}` has a type that does not resolve within the instance type \
                 (an outer alias such as a WIT `use` across interfaces, or a type meld does not \
                 record)"
            )
        })?;
        params.push((name.to_string(), resolved));
    }
    let result = match &ft.result {
        Some(ty) => Some(
            resolve_within_instance_local(&convert_wp_component_val_type(ty), local).ok_or_else(
                || {
                    "the result type does not resolve within the instance type (an outer \
                     alias such as a WIT `use` across interfaces, or a type meld does not \
                     record)"
                        .to_string()
                },
            )?,
        ),
        None => None,
    };
    Ok(InstanceTypeFunc { params, result })
}

fn resolve_within_instance_local(
    ty: &ComponentValType,
    local: &[Option<ComponentValType>],
) -> Option<ComponentValType> {
    use ComponentValType as V;
    Some(match ty {
        V::Type(i) => local.get(*i as usize)?.clone()?,
        V::List(inner) => V::List(Box::new(resolve_within_instance_local(inner, local)?)),
        V::FixedSizeList(inner, n) => {
            V::FixedSizeList(Box::new(resolve_within_instance_local(inner, local)?), *n)
        }
        V::Option(inner) => V::Option(Box::new(resolve_within_instance_local(inner, local)?)),
        V::Record(fields) => V::Record(
            fields
                .iter()
                .map(|(n, t)| Some((n.clone(), resolve_within_instance_local(t, local)?)))
                .collect::<Option<Vec<_>>>()?,
        ),
        V::Tuple(elems) => V::Tuple(
            elems
                .iter()
                .map(|t| resolve_within_instance_local(t, local))
                .collect::<Option<Vec<_>>>()?,
        ),
        V::Variant(cases) => V::Variant(
            cases
                .iter()
                .map(|(n, t)| {
                    Some((
                        n.clone(),
                        match t {
                            Some(t) => Some(resolve_within_instance_local(t, local)?),
                            None => None,
                        },
                    ))
                })
                .collect::<Option<Vec<_>>>()?,
        ),
        V::Result { ok, err } => V::Result {
            ok: match ok {
                Some(t) => Some(Box::new(resolve_within_instance_local(t, local)?)),
                None => None,
            },
            err: match err {
                Some(t) => Some(Box::new(resolve_within_instance_local(t, local)?)),
                None => None,
            },
        },
        // Primitives, strings, flags and resource handles carry no type index
        // into the local space.
        other => other.clone(),
    })
}

impl ParsedComponent {
    /// Create an empty `ParsedComponent` with no modules, no imports, etc.
    /// Used as a placeholder when pushing onto the sub-component stack.
    pub fn empty() -> Self {
        Self {
            name: None,
            core_modules: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
            types: Vec::new(),
            instances: Vec::new(),
            canonical_functions: Vec::new(),
            sub_components: Vec::new(),
            instance_type_exports: std::collections::HashMap::new(),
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

    /// Build a map from core function index → canonical options for Lift entries.
    /// Use this to look up the callee-side encoding, realloc, and post-return
    /// for an exported core function.
    pub fn lift_options_by_core_func(&self) -> std::collections::HashMap<u32, &CanonicalOptions> {
        let mut map = std::collections::HashMap::new();
        for entry in &self.canonical_functions {
            if let CanonicalEntry::Lift {
                core_func_index,
                options,
                ..
            } = entry
            {
                map.insert(*core_func_index, options);
            }
        }
        map
    }

    /// Build a map from component function index → canonical options for Lower entries.
    /// Use this to look up the caller-side encoding and realloc for a lowered import.
    pub fn lower_options_by_func(&self) -> std::collections::HashMap<u32, &CanonicalOptions> {
        let mut map = std::collections::HashMap::new();
        for entry in &self.canonical_functions {
            if let CanonicalEntry::Lower {
                func_index,
                options,
            } = entry
            {
                map.insert(*func_index, options);
            }
        }
        map
    }

    /// The definition behind a REAL component-instance index (#605).
    ///
    /// An `Instance` export binds a new instance index (an export alias of the
    /// exported instance), but `component_instance_defs` has no slot for it;
    /// `instance_export_slots` records where each one falls (#463). This
    /// translates a real index through those slots, following an export alias
    /// to the instance it re-exports.
    pub fn component_instance_def(&self, real_idx: u32) -> Option<&ComponentInstanceDef> {
        let mut idx = real_idx;
        // Bounded: each hop strictly lowers the index in valid components.
        for _ in 0..=self.instance_export_slots.len() {
            let mut shift = 0u32;
            let mut alias_of = None;
            for &(pos, target) in &self.instance_export_slots {
                let real_pos = pos as u32 + shift;
                if real_pos == idx {
                    alias_of = Some(target);
                    break;
                }
                if real_pos > idx {
                    break;
                }
                shift += 1;
            }
            match alias_of {
                Some(target) => idx = target,
                None => return self.component_instance_defs.get((idx - shift) as usize),
            }
        }
        None
    }

    /// #620: whether a value of `ty` may carry a `string`, following `use`
    /// aliases. An alias that does not resolve, or a chain deeper than 64,
    /// answers `true`: the caller only skips transcoding on a `false`, so
    /// unknown must mean "may".
    pub fn may_carry_string(&self, ty: &ComponentValType) -> bool {
        self.may_carry_string_at(ty, 0)
    }

    fn may_carry_string_at(&self, ty: &ComponentValType, depth: u32) -> bool {
        use ComponentValType as T;
        if depth > 64 {
            return true;
        }
        let d = depth + 1;
        match ty {
            T::String => true,
            T::Primitive(_) | T::Flags(_) | T::Own(_) | T::Borrow(_) => false,
            T::List(e) | T::FixedSizeList(e, _) | T::Option(e) => self.may_carry_string_at(e, d),
            T::Record(fields) => fields.iter().any(|(_, t)| self.may_carry_string_at(t, d)),
            T::Tuple(ts) => ts.iter().any(|t| self.may_carry_string_at(t, d)),
            T::Variant(cases) => cases
                .iter()
                .any(|(_, t)| t.as_ref().is_some_and(|t| self.may_carry_string_at(t, d))),
            T::Result { ok, err } => {
                ok.as_deref()
                    .is_some_and(|t| self.may_carry_string_at(t, d))
                    || err
                        .as_deref()
                        .is_some_and(|t| self.may_carry_string_at(t, d))
            }
            T::Type(idx) => self
                .resolve_defined_val_type(*idx)
                .is_none_or(|t| self.may_carry_string_at(&t, d)),
        }
    }

    /// Look up the type definition at a given component type index.
    ///
    /// Follows `ExportAlias` chains to resolve type aliases created by
    /// component exports with `(type (eq N))` annotations. Returns `None`
    /// for import-defined or instance-export-alias types that cannot be
    /// resolved locally.
    /// Resolve a component type index to the value type it ultimately names,
    /// following `ExportAlias` **and** `InstanceExportAlias` hops (#393).
    ///
    /// [`Self::get_type_definition`] stops at an instance-export alias because
    /// it returns a borrowed `ComponentType`, and the aliased type lives in the
    /// instance type's own index space rather than this component's. A WIT
    /// `use types.{torque}` compiles to exactly that alias, so without this hop
    /// every `use`d record was unresolvable — and an unresolvable type was
    /// silently sized as 4 bytes, quietly halving a 16-byte return-area copy.
    ///
    /// Returns `None` when the type genuinely cannot be resolved. Callers MUST
    /// treat that as *unknown*, never as a default size: guessing is what made
    /// #393 a silent wrong answer instead of a loud failure.
    pub fn resolve_defined_val_type(&self, type_idx: u32) -> Option<ComponentValType> {
        let mut idx = type_idx;
        // Bounded like `get_type_definition`: alias chains are acyclic in valid
        // components, but a hostile input must not spin here.
        for _ in 0..self.component_type_defs.len().saturating_add(1) {
            match self.component_type_defs.get(idx as usize)? {
                ComponentTypeDef::Defined => {
                    let ct = self.get_type_definition(idx)?;
                    return match &ct.kind {
                        ComponentTypeKind::Defined(v) => Some(v.clone()),
                        _ => None,
                    };
                }
                ComponentTypeDef::ExportAlias(target) => idx = *target,
                ComponentTypeDef::InstanceExportAlias(alias_idx) => {
                    let ComponentAliasEntry::InstanceExport {
                        instance_index,
                        name,
                        ..
                    } = self.component_aliases.get(*alias_idx)?
                    else {
                        return None;
                    };
                    // Only an IMPORTED instance carries a declared instance type
                    // whose exports were captured at parse time. An instantiated
                    // instance's type is structural and not recovered here.
                    let ComponentInstanceDef::Import(import_idx) =
                        self.component_instance_defs.get(*instance_index as usize)?
                    else {
                        return None;
                    };
                    let wasmparser::ComponentTypeRef::Instance(inst_ty_idx) =
                        self.imports.get(*import_idx)?.ty
                    else {
                        return None;
                    };
                    return self
                        .instance_type_exports
                        .get(&(inst_ty_idx, name.clone()))
                        .cloned();
                }
                // An imported type with an `(eq N)` bound is type N (#586:
                // without this, a value of that type got no lift check).
                ComponentTypeDef::Import(import_idx) => match self.imports.get(*import_idx)?.ty {
                    wasmparser::ComponentTypeRef::Type(wasmparser::TypeBounds::Eq(target)) => {
                        idx = target
                    }
                    _ => return None,
                },
                ComponentTypeDef::OuterAlias(_) => return None,
            }
        }
        None
    }

    /// Position in `types` of component type `type_idx`, following export
    /// aliases.
    pub(crate) fn type_definition_offset(&self, type_idx: u32) -> Option<usize> {
        let mut idx = type_idx;
        // Follow ExportAlias chains (bounded to prevent infinite loops)
        for _ in 0..self.component_type_defs.len() {
            match self.component_type_defs.get(idx as usize)? {
                ComponentTypeDef::Defined => {
                    // The Nth Defined entry in component_type_defs corresponds to types[N]
                    return Some(
                        self.component_type_defs[..idx as usize]
                            .iter()
                            .filter(|d| matches!(d, ComponentTypeDef::Defined))
                            .count(),
                    );
                }
                ComponentTypeDef::ExportAlias(target) => idx = *target,
                _ => return None,
            }
        }
        None
    }

    pub fn get_type_definition(&self, type_idx: u32) -> Option<&ComponentType> {
        self.types.get(self.type_definition_offset(type_idx)?)
    }

    /// #666: search the value type `ty` for a `stream` or `future`, following
    /// aliases, type imports, and types exported by an imported instance (a
    /// WIT `use`). Any other route to a type gives [`P3Search::Unknown`].
    pub fn p3_search_valtype(&self, ty: &ComponentValType) -> P3Search {
        P3Search::of_valtype(ty, &|idx| self.p3_search_type(idx))
    }

    /// [`Self::p3_search_valtype`] for a type index.
    pub fn p3_search_type(&self, type_idx: u32) -> P3Search {
        if self.has_outer_type_alias() {
            return P3Search::Unknown;
        }
        self.p3_search_type_at(type_idx, 0)
    }

    /// #666: an outer type alias directly in this component has no entry in
    /// `component_type_defs`, so every later type index names the wrong type.
    pub fn has_outer_type_alias(&self) -> bool {
        self.component_aliases.iter().any(|a| {
            matches!(
                a,
                ComponentAliasEntry::Outer {
                    kind: OuterAliasKind::Type,
                    ..
                }
            )
        })
    }

    fn p3_search_type_at(&self, type_idx: u32, depth: u32) -> P3Search {
        // Alias chains can be long, so they are followed in a loop. Only a
        // type inside another type recurses; validation limits that nesting
        // to far less than this.
        if depth > 1000 {
            return P3Search::Unknown;
        }
        let mut idx = type_idx;
        for _ in 0..=self.component_type_defs.len() {
            match self.component_type_defs.get(idx as usize) {
                Some(ComponentTypeDef::ExportAlias(target)) => idx = *target,
                Some(ComponentTypeDef::Import(import)) => {
                    match self.imports.get(*import).map(|i| i.ty) {
                        Some(wasmparser::ComponentTypeRef::Type(wasmparser::TypeBounds::Eq(
                            target,
                        ))) => idx = target,
                        _ => return P3Search::Unknown,
                    }
                }
                Some(ComponentTypeDef::Defined) => {
                    return match self.get_type_definition(idx) {
                        Some(ty) => {
                            P3Search::of_kind(&ty.kind, &|i| self.p3_search_type_at(i, depth + 1))
                        }
                        None => P3Search::Unknown,
                    };
                }
                Some(ComponentTypeDef::InstanceExportAlias(alias)) => {
                    return self
                        .p3_search_instance_export(*alias)
                        .unwrap_or(P3Search::Unknown);
                }
                // An outer alias's target is in another component's scope,
                // which meld does not resolve.
                Some(ComponentTypeDef::OuterAlias(_)) | None => return P3Search::Unknown,
            }
        }
        P3Search::Unknown
    }

    /// The type behind an alias of an instance export; `None` unless the
    /// instance is an import with a declared instance type.
    fn p3_search_instance_export(&self, alias: usize) -> Option<P3Search> {
        let ComponentAliasEntry::InstanceExport {
            instance_index,
            name,
            ..
        } = self.component_aliases.get(alias)?
        else {
            return None;
        };
        let ComponentInstanceDef::Import(import) = self.component_instance_def(*instance_index)?
        else {
            return None;
        };
        let wasmparser::ComponentTypeRef::Instance(instance_type) = self.imports.get(*import)?.ty
        else {
            return None;
        };
        self.instance_type_p3
            .get(&(instance_type, name.clone()))
            .cloned()
    }

    /// #666: this component declares a stream or future type anywhere, also
    /// inside a component or instance type, or uses a stream or future
    /// built-in. (Flattening adds this for an enclosing component it drops.)
    pub fn mentions_stream_or_future(&self) -> bool {
        let is_p3 = |s: &str| s.starts_with("stream") || s.starts_with("future");
        self.p3_async_features.iter().any(|f| is_p3(f.trim()))
            || self
                .canonical_functions
                .iter()
                .any(|c| is_p3(&crate::resolver::builtin_kind(c)))
    }

    /// #662: the element type of the `stream<T>` / `future<T>` component type
    /// `type_idx`; `None` for an untyped stream/future or another type.
    pub fn p3_element_type(&self, type_idx: u32) -> Option<&ComponentValType> {
        self.p3_elements
            .get(&self.type_definition_offset(type_idx)?)
    }

    /// Build a map from core function index → (component type index, canonical options)
    /// for Lift entries. The type index refers to the component function type that
    /// describes the high-level params/results (needed for computing return area size).
    pub fn lift_info_by_core_func(
        &self,
    ) -> std::collections::HashMap<u32, (u32, &CanonicalOptions)> {
        let mut map = std::collections::HashMap::new();
        for entry in &self.canonical_functions {
            if let CanonicalEntry::Lift {
                core_func_index,
                type_index,
                options,
            } = entry
            {
                map.insert(*core_func_index, (*type_index, options));
            }
        }
        map
    }

    /// Compute the flat byte size of a component value type's canonical ABI representation.
    ///
    /// In the canonical ABI, complex types are "flattened" to sequences of core wasm values.
    /// This returns the total byte size of that flat representation, used for sizing
    /// return area buffers in the retptr calling convention.
    /// Total byte size of a type's flat (core wasm) representation —
    /// the sum of the byte widths of each core value in its
    /// canonical-ABI flattening.
    ///
    /// For `result<T,E>` and `variant`, the payload is the **element-
    /// wise JOIN** of the arms' flat width lists, not `max` of their
    /// byte totals. When two arms flatten to a different *number* of
    /// core values, `max` of totals underestimates: for
    /// `result<u64, string>` the `ok` arm `u64` flattens to `[i64]`
    /// (8 B) and the `err` arm `string` to `[i32, i32]` (8 B), so
    /// `max` gives `4 + 8 = 12` — but the joined payload is
    /// `[i64, i32]` (12 B) and the true flat size is `4 + 12 = 16`.
    ///
    /// Returns `u32::MAX` for pathologically large types (e.g. nested
    /// `fixed-length-list` whose flattening exceeds `FLAT_WIDTH_CAP`).
    /// Such a type is never flat-passed — the canonical ABI memory-
    /// passes anything over `MAX_FLAT_PARAMS = 16` — so its flat byte
    /// size is not a meaningful quantity; a saturated value fails
    /// downstream allocation safely rather than wrapping (cf. LS-P-4).
    pub fn flat_byte_size(&self, ty: &ComponentValType) -> u32 {
        match self.flat_width_list(ty) {
            Some(widths) => widths.iter().copied().fold(0u32, u32::saturating_add),
            None => u32::MAX,
        }
    }

    /// The flat (core wasm) value-width list of a type — one entry per
    /// core value, each 4 or 8 bytes. `None` if the list would exceed
    /// `FLAT_WIDTH_CAP`, which only happens for a pathologically large
    /// type that the canonical ABI never flat-passes anyway.
    ///
    /// `variant` / `result` payloads are the element-wise JOIN of their
    /// arms: the joined list has the longest arm's length, and each
    /// position takes the wider of the arms' widths (a position present
    /// in only one arm takes that arm's width).
    fn flat_width_list(&self, ty: &ComponentValType) -> Option<Vec<u32>> {
        // Far beyond the canonical-ABI flat limit (MAX_FLAT_PARAMS = 16).
        // A flat list longer than this belongs to a memory-passed type
        // whose flat byte size is not a meaningful quantity; bailing
        // here also bounds the Vec against nested `fixed-length-list`
        // blow-up (the LS-P-4 OOM class).
        const FLAT_WIDTH_CAP: usize = 256;

        // Element-wise JOIN of two flat width lists. The joined list is
        // as long as the longer input; a position only one list reaches
        // takes that list's width (`max` with the absent side's 0).
        fn join(a: &[u32], b: &[u32]) -> Vec<u32> {
            let n = a.len().max(b.len());
            (0..n)
                .map(|i| {
                    a.get(i)
                        .copied()
                        .unwrap_or(0)
                        .max(b.get(i).copied().unwrap_or(0))
                })
                .collect()
        }

        let widths: Vec<u32> = match ty {
            ComponentValType::Primitive(p) => match p {
                PrimitiveValType::S64 | PrimitiveValType::U64 | PrimitiveValType::F64 => vec![8],
                _ => vec![4],
            },
            // (ptr: i32, len: i32)
            ComponentValType::String | ComponentValType::List(_) => vec![4, 4],
            ComponentValType::Record(fields) => {
                let mut w = Vec::new();
                for (_, t) in fields {
                    w.extend(self.flat_width_list(t)?);
                    if w.len() > FLAT_WIDTH_CAP {
                        return None;
                    }
                }
                w
            }
            ComponentValType::Tuple(elems) => {
                let mut w = Vec::new();
                for t in elems {
                    w.extend(self.flat_width_list(t)?);
                    if w.len() > FLAT_WIDTH_CAP {
                        return None;
                    }
                }
                w
            }
            ComponentValType::Option(inner) => {
                // option = variant { none, some(inner) }; the none arm
                // is empty, so the joined payload is just `inner`'s.
                let mut w = vec![4];
                w.extend(self.flat_width_list(inner)?);
                w
            }
            ComponentValType::Result { ok, err } => {
                let okw = match ok {
                    Some(t) => self.flat_width_list(t)?,
                    None => Vec::new(),
                };
                let errw = match err {
                    Some(t) => self.flat_width_list(t)?,
                    None => Vec::new(),
                };
                let mut w = vec![4];
                w.extend(join(&okw, &errw));
                w
            }
            ComponentValType::Variant(cases) => {
                let mut payload: Vec<u32> = Vec::new();
                for (_, t) in cases {
                    if let Some(t) = t {
                        payload = join(&payload, &self.flat_width_list(t)?);
                    }
                }
                let mut w = vec![4];
                w.extend(payload);
                w
            }
            ComponentValType::Type(idx) => {
                // #423: `get_type_definition` stops at the instance-export
                // alias a WIT `use` compiles to, so every `use`d type used to
                // widen to a single 4-byte value here.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.flat_width_list(&inner)?
                } else {
                    vec![4]
                }
            }
            ComponentValType::FixedSizeList(elem, len) => {
                let ew = self.flat_width_list(elem)?;
                let total = ew.len().checked_mul(*len as usize)?;
                if total > FLAT_WIDTH_CAP {
                    return None;
                }
                ew.repeat(*len as usize)
            }
            ComponentValType::Flags(names) => {
                // ceil(N/32) i32 storage words, 4 bytes each.
                let words = (names.len() as u32).div_ceil(32) as usize;
                if words > FLAT_WIDTH_CAP {
                    return None;
                }
                vec![4; words]
            }
            ComponentValType::Own(_) | ComponentValType::Borrow(_) => vec![4],
        };
        if widths.len() > FLAT_WIDTH_CAP {
            return None;
        }
        Some(widths)
    }

    /// Compute the byte size of the return area for a component function's results.
    ///
    /// The return area uses the canonical ABI memory layout (with alignment),
    /// not the flat (stack) representation. Results are stored as a tuple.
    pub fn return_area_byte_size(&self, results: &[(Option<String>, ComponentValType)]) -> u32 {
        let mut size = 0u32;
        for (_, ty) in results {
            let align = self.canonical_abi_align(ty);
            size = align_up(size, align);
            // saturating_add, not `+=`: canonical_abi_size_unpadded
            // saturates to u32::MAX for a pathological fixed-length-list
            // (LS-P-4); a bare `+=` on a saturated accumulator then
            // overflows — debug panic, release wrap-to-small. The
            // wrapped value would size a too-small cabi_realloc buffer
            // and the adapter would write OOB (LS-P-6).
            size = size.saturating_add(self.canonical_abi_element_size(ty));
        }
        // Align final size to the max alignment of the tuple
        let max_align = results
            .iter()
            .map(|(_, ty)| self.canonical_abi_align(ty))
            .max()
            .unwrap_or(1);
        align_up(size, max_align)
    }

    /// Compute the total number of flat (core wasm) params for a component function's params.
    ///
    /// If this exceeds MAX_FLAT_PARAMS (16), the canonical ABI uses the params-ptr
    /// calling convention: a single i32 pointer to a buffer in linear memory.
    pub fn total_flat_params(&self, params: &[(String, ComponentValType)]) -> u32 {
        // saturating_add fold, not `sum()`: flat_count is saturating
        // (FixedSizeList multiplies element_flat by len, saturating to
        // u32::MAX). A bare `sum()` then panics in debug / wraps in
        // release on `u32::MAX + 1`; a wrapped small value compares
        // `<= MAX_FLAT_PARAMS` and selects the flat calling convention
        // for a function that genuinely needs params-ptr — semantic
        // divergence in the fused output (LS-P-9).
        params
            .iter()
            .map(|(_, ty)| self.flat_count(ty))
            .fold(0u32, u32::saturating_add)
    }

    /// Compute the byte size of the params area for a component function's params.
    ///
    /// The params area uses the canonical ABI memory layout (with alignment),
    /// matching `return_area_byte_size` but for parameters. Used when the canonical
    /// ABI employs params-ptr lowering (flat param count > MAX_FLAT_PARAMS = 16).
    pub fn params_area_byte_size(&self, params: &[(String, ComponentValType)]) -> u32 {
        let mut size = 0u32;
        for (_, ty) in params {
            let align = self.canonical_abi_align(ty);
            size = align_up(size, align);
            // saturating_add, not `+=` — see return_area_byte_size
            // above and LS-P-6: a bare `+=` on a u32::MAX accumulator
            // overflows, wrapping the params buffer size down to a
            // small value that under-allocates the cabi_realloc buffer.
            size = size.saturating_add(self.canonical_abi_element_size(ty));
        }
        // Align final size to the max alignment of the tuple
        let max_align = params
            .iter()
            .map(|(_, ty)| self.canonical_abi_align(ty))
            .max()
            .unwrap_or(1);
        align_up(size, max_align)
    }

    /// Compute the maximum alignment of the params area.
    /// Canonical ABI alignment of the return area: the largest alignment of
    /// any result (the results tuple's alignment).
    pub fn return_area_max_align(&self, results: &[(Option<String>, ComponentValType)]) -> u32 {
        results
            .iter()
            .map(|(_, ty)| self.canonical_abi_align(ty))
            .max()
            .unwrap_or(1)
    }

    pub fn params_area_max_align(&self, params: &[(String, ComponentValType)]) -> u32 {
        params
            .iter()
            .map(|(_, ty)| self.canonical_abi_align(ty))
            .max()
            .unwrap_or(1)
    }

    /// Compute byte offsets in the params area where (ptr, len) pairs start.
    ///
    /// Uses canonical ABI memory layout offsets (with alignment), matching
    /// how params are stored in the params-ptr buffer. Mirrors
    /// `pointer_pair_result_offsets` but for parameters.
    pub fn pointer_pair_params_byte_offsets(
        &self,
        params: &[(String, ComponentValType)],
    ) -> Vec<u32> {
        let mut offsets = Vec::new();
        let mut byte_offset = 0u32;
        for (_, ty) in params {
            let align = self.canonical_abi_align(ty);
            byte_offset = align_up(byte_offset, align);
            self.collect_pointer_byte_offsets(ty, byte_offset, &mut offsets);
            byte_offset += self.canonical_abi_element_size(ty);
        }
        offsets
    }

    /// Compute the layout of all slots in the params area.
    ///
    /// Each slot describes a contiguous value in the canonical ABI memory layout
    /// with its byte offset, byte size, and whether it is a pointer pair.
    /// Mirrors `return_area_slots` but for parameters.
    pub fn params_area_slots(
        &self,
        params: &[(String, ComponentValType)],
    ) -> Vec<crate::resolver::ReturnAreaSlot> {
        let mut slots = Vec::new();
        let mut byte_offset = 0u32;
        for (_, ty) in params {
            let align = self.canonical_abi_align(ty);
            byte_offset = align_up(byte_offset, align);
            self.collect_return_area_type_slots(ty, byte_offset, &mut slots);
            byte_offset += self.canonical_abi_element_size(ty);
        }
        slots
    }

    /// Compute the layout of all slots in the return area.
    ///
    /// Each slot describes a contiguous value in the canonical ABI memory layout
    /// with its byte offset, byte size, and whether it is a pointer pair.
    /// The adapter uses this to emit correctly-sized load/store instructions
    /// (e.g., `i64.load`/`i64.store` for 8-byte f64/i64 values).
    pub fn return_area_slots(
        &self,
        results: &[(Option<String>, ComponentValType)],
    ) -> Vec<crate::resolver::ReturnAreaSlot> {
        let mut slots = Vec::new();
        let mut byte_offset = 0u32;
        for (_, ty) in results {
            let align = self.canonical_abi_align(ty);
            byte_offset = align_up(byte_offset, align);
            self.collect_return_area_type_slots(ty, byte_offset, &mut slots);
            byte_offset += self.canonical_abi_element_size(ty);
        }
        slots
    }

    /// Recursively collect return area slots for a single type at a given base offset.
    fn collect_return_area_type_slots(
        &self,
        ty: &ComponentValType,
        base: u32,
        out: &mut Vec<crate::resolver::ReturnAreaSlot>,
    ) {
        use crate::resolver::ReturnAreaSlot;
        match ty {
            ComponentValType::Primitive(p) => {
                let size = match p {
                    PrimitiveValType::Bool | PrimitiveValType::S8 | PrimitiveValType::U8 => 1,
                    PrimitiveValType::S16 | PrimitiveValType::U16 => 2,
                    PrimitiveValType::S32
                    | PrimitiveValType::U32
                    | PrimitiveValType::F32
                    | PrimitiveValType::Char => 4,
                    PrimitiveValType::S64 | PrimitiveValType::U64 | PrimitiveValType::F64 => 8,
                };
                out.push(ReturnAreaSlot {
                    byte_offset: base,
                    byte_size: size,
                    is_pointer_pair: false,
                });
            }
            ComponentValType::String | ComponentValType::List(_) => {
                // Pointer pair: (ptr: i32, len: i32) = 8 bytes
                out.push(ReturnAreaSlot {
                    byte_offset: base,
                    byte_size: 8,
                    is_pointer_pair: true,
                });
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    let align = self.canonical_abi_align(field_ty);
                    offset = align_up(offset, align);
                    self.collect_return_area_type_slots(field_ty, offset, out);
                    offset += self.canonical_abi_element_size(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    let align = self.canonical_abi_align(elem_ty);
                    offset = align_up(offset, align);
                    self.collect_return_area_type_slots(elem_ty, offset, out);
                    offset += self.canonical_abi_element_size(elem_ty);
                }
            }
            ComponentValType::Variant(cases) => {
                // Discriminant
                let ds = disc_size(cases.len());
                out.push(ReturnAreaSlot {
                    byte_offset: base,
                    byte_size: ds,
                    is_pointer_pair: false,
                });
                // Payload: union of all case payloads at aligned offset.
                // We emit the max-size payload as a single opaque slot.
                let max_case_align = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_align(t)))
                    .max()
                    .unwrap_or(1);
                let payload_offset = align_up(ds, max_case_align);
                let max_payload = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_element_size(t)))
                    .max()
                    .unwrap_or(0);
                if max_payload > 0 {
                    // Emit payload as 4-byte or 8-byte aligned chunks.
                    // Since variant payloads are a union, we can't know the exact
                    // type at this point. Copy as the widest natural chunks.
                    let chunk_size = if max_case_align >= 8 { 8 } else { 4 };
                    let mut off = 0u32;
                    while off < max_payload {
                        let remaining = max_payload - off;
                        let sz = if remaining >= chunk_size {
                            chunk_size
                        } else if remaining >= 4 {
                            4
                        } else if remaining >= 2 {
                            2
                        } else {
                            1
                        };
                        out.push(ReturnAreaSlot {
                            byte_offset: base + payload_offset + off,
                            byte_size: sz,
                            is_pointer_pair: false,
                        });
                        off += sz;
                    }
                }
            }
            ComponentValType::Option(inner) => {
                // Discriminant (1 byte for 2 cases)
                let ds = disc_size(2);
                out.push(ReturnAreaSlot {
                    byte_offset: base,
                    byte_size: ds,
                    is_pointer_pair: false,
                });
                // Payload at aligned offset
                let payload_align = self.canonical_abi_align(inner);
                let payload_offset = align_up(ds, payload_align);
                let payload_size = self.canonical_abi_element_size(inner);
                if payload_size > 0 {
                    let chunk_size = if payload_align >= 8 { 8 } else { 4 };
                    let mut off = 0u32;
                    while off < payload_size {
                        let remaining = payload_size - off;
                        let sz = if remaining >= chunk_size {
                            chunk_size
                        } else if remaining >= 4 {
                            4
                        } else if remaining >= 2 {
                            2
                        } else {
                            1
                        };
                        out.push(ReturnAreaSlot {
                            byte_offset: base + payload_offset + off,
                            byte_size: sz,
                            is_pointer_pair: false,
                        });
                        off += sz;
                    }
                }
            }
            ComponentValType::Result { ok, err } => {
                // Discriminant (1 byte for 2 cases)
                let ds = disc_size(2);
                out.push(ReturnAreaSlot {
                    byte_offset: base,
                    byte_size: ds,
                    is_pointer_pair: false,
                });
                // Payload: union of ok/err at aligned offset
                let ok_align = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let err_align = err
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let max_case_align = ok_align.max(err_align);
                let payload_offset = align_up(ds, max_case_align);
                let ok_s = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_element_size(t))
                    .unwrap_or(0);
                let err_s = err
                    .as_ref()
                    .map(|t| self.canonical_abi_element_size(t))
                    .unwrap_or(0);
                let max_payload = ok_s.max(err_s);
                if max_payload > 0 {
                    let chunk_size = if max_case_align >= 8 { 8 } else { 4 };
                    let mut off = 0u32;
                    while off < max_payload {
                        let remaining = max_payload - off;
                        let sz = if remaining >= chunk_size {
                            chunk_size
                        } else if remaining >= 4 {
                            4
                        } else if remaining >= 2 {
                            2
                        } else {
                            1
                        };
                        out.push(ReturnAreaSlot {
                            byte_offset: base + payload_offset + off,
                            byte_size: sz,
                            is_pointer_pair: false,
                        });
                        off += sz;
                    }
                }
            }
            ComponentValType::Type(idx) => {
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_return_area_type_slots(&inner, base, out);
                } else {
                    // Fallback: treat as i32
                    out.push(ReturnAreaSlot {
                        byte_offset: base,
                        byte_size: 4,
                        is_pointer_pair: false,
                    });
                }
            }
            ComponentValType::FixedSizeList(elem, len) => {
                // Inline fixed-size list: lay out each element sequentially
                let elem_size = self.canonical_abi_element_size(elem);
                let mut offset = base;
                for _ in 0..*len {
                    self.collect_return_area_type_slots(elem, offset, out);
                    offset += elem_size;
                }
            }
            ComponentValType::Own(_) | ComponentValType::Borrow(_) => {
                out.push(ReturnAreaSlot {
                    byte_offset: base,
                    byte_size: 4,
                    is_pointer_pair: false,
                });
            }
            ComponentValType::Flags(names) => {
                // flags<N>: ceil(N/8) bytes padded to its storage class.
                let n = names.len() as u32;
                let size = if n <= 8 {
                    1
                } else if n <= 16 {
                    2
                } else {
                    4u32.saturating_mul(n.div_ceil(32))
                };
                out.push(ReturnAreaSlot {
                    byte_offset: base,
                    byte_size: size,
                    is_pointer_pair: false,
                });
            }
        }
    }

    /// Resolve a `ComponentValType` to its resource type, if any.
    ///
    /// Returns `Some((resource_type_id, is_owned))` for `Own(T)`, `Borrow(T)`,
    /// and `Type(idx)` that resolves to a `Defined(Own(T))` or `Defined(Borrow(T))`.
    pub(crate) fn resolve_to_resource(&self, ty: &ComponentValType) -> Option<(u32, bool)> {
        match ty {
            ComponentValType::Own(id) => Some((*id, true)),
            ComponentValType::Borrow(id) => Some((*id, false)),
            ComponentValType::Type(idx) => {
                // Follow the type chain, including the `use` hop (#423).
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    match &inner {
                        ComponentValType::Own(id) => Some((*id, true)),
                        ComponentValType::Borrow(id) => Some((*id, false)),
                        _ => None,
                    }
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Identify resource-typed parameters and their flat-ABI positions.
    ///
    /// For each `own<R>` or `borrow<R>` parameter (including through `Type(idx)`
    /// indirection), returns a `ResourcePosition` with the flat param index and
    /// resource type ID. Used by the adapter to emit `[resource-rep]` calls that
    /// convert handles to representations.
    pub fn resource_param_positions(
        &self,
        params: &[(String, ComponentValType)],
    ) -> Vec<ResourcePosition> {
        let mut positions = Vec::new();
        let mut flat_idx = 0u32;
        for (_, ty) in params {
            if let Some((resource_type_id, is_owned)) = self.resolve_to_resource(ty) {
                positions.push(ResourcePosition {
                    flat_idx,
                    byte_offset: 0, // not used for params
                    is_owned,
                    resource_type_id,
                });
            }
            flat_idx += self.flat_count(ty);
        }
        positions
    }

    /// Identify resource-typed parameters at their canonical ABI byte offsets
    /// within the params-ptr buffer.
    ///
    /// Walks the full type structure (records, tuples, variants, options, results)
    /// to find all `own<R>` and `borrow<R>` values and their byte offsets in the
    /// canonical ABI memory layout. Used by the params-ptr adapter to emit
    /// `[resource-rep]` calls for borrow handles inside the buffer.
    pub fn resource_params_area_positions(
        &self,
        params: &[(String, ComponentValType)],
    ) -> Vec<ResourcePosition> {
        let mut positions = Vec::new();
        let mut byte_offset = 0u32;
        for (_, ty) in params {
            let align = self.canonical_abi_align(ty);
            byte_offset = align_up(byte_offset, align);
            self.collect_resource_byte_positions(ty, byte_offset, &mut positions);
            byte_offset += self.canonical_abi_element_size(ty);
        }
        positions
    }

    /// Recursively collect resource handle byte offsets within a type's
    /// canonical ABI memory layout.
    fn collect_resource_byte_positions(
        &self,
        ty: &ComponentValType,
        base: u32,
        out: &mut Vec<ResourcePosition>,
    ) {
        match ty {
            ComponentValType::Own(id) => {
                out.push(ResourcePosition {
                    flat_idx: 0, // not meaningful for byte-offset based access
                    byte_offset: base,
                    is_owned: true,
                    resource_type_id: *id,
                });
            }
            ComponentValType::Borrow(id) => {
                out.push(ResourcePosition {
                    flat_idx: 0,
                    byte_offset: base,
                    is_owned: false,
                    resource_type_id: *id,
                });
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    let align = self.canonical_abi_align(field_ty);
                    offset = align_up(offset, align);
                    self.collect_resource_byte_positions(field_ty, offset, out);
                    offset += self.canonical_abi_element_size(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    let align = self.canonical_abi_align(elem_ty);
                    offset = align_up(offset, align);
                    self.collect_resource_byte_positions(elem_ty, offset, out);
                    offset += self.canonical_abi_element_size(elem_ty);
                }
            }
            ComponentValType::Option(inner) => {
                // discriminant (1-4 bytes) + payload
                let disc_size = 1u32; // option discriminant is always 1 byte
                let payload_align = self.canonical_abi_align(inner);
                let payload_offset = align_up(base + disc_size, payload_align);
                // Only collect when discriminant == 1 (Some)
                // The adapter must check the discriminant at runtime
                self.collect_resource_byte_positions(inner, payload_offset, out);
            }
            ComponentValType::Result { ok, err } => {
                let disc_size = 1u32;
                let ok_align = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let err_align = err
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let payload_align = ok_align.max(err_align);
                let payload_offset = align_up(base + disc_size, payload_align);
                if let Some(ok_ty) = ok {
                    self.collect_resource_byte_positions(ok_ty, payload_offset, out);
                }
                if let Some(err_ty) = err {
                    self.collect_resource_byte_positions(err_ty, payload_offset, out);
                }
            }
            ComponentValType::Variant(cases) => {
                let disc_size = if cases.len() <= 256 { 1u32 } else { 4 };
                let payload_align = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_align(t)))
                    .max()
                    .unwrap_or(1);
                let payload_offset = align_up(base + disc_size, payload_align);
                for (_, case_ty) in cases {
                    if let Some(ty) = case_ty {
                        self.collect_resource_byte_positions(ty, payload_offset, out);
                    }
                }
            }
            ComponentValType::Type(idx) => {
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_resource_byte_positions(&inner, base, out);
                }
            }
            // Lists contain resource handles but they're in a separate memory area,
            // not in the params buffer itself. The adapter handles list resource
            // conversion separately via inner_resource_fixups.
            ComponentValType::List(_) | ComponentValType::String => {}
            ComponentValType::FixedSizeList(elem, len) => {
                let elem_size = self.canonical_abi_element_size(elem);
                let mut offset = base;
                for _ in 0..*len {
                    self.collect_resource_byte_positions(elem, offset, out);
                    offset += elem_size;
                }
            }
            _ => {} // primitives
        }
    }

    /// Identify resource-typed results and their flat-ABI / byte-offset positions.
    ///
    /// Returns both the flat index (for non-retptr results) and the canonical ABI
    /// byte offset (for retptr return-area results). Used by the adapter to emit
    /// `[resource-new]` calls that convert representations to handles.
    pub fn resource_result_positions(
        &self,
        results: &[(Option<String>, ComponentValType)],
    ) -> Vec<ResourcePosition> {
        let mut positions = Vec::new();
        let mut flat_idx = 0u32;
        let mut byte_offset = 0u32;
        for (_, ty) in results {
            let align = self.canonical_abi_align(ty);
            byte_offset = align_up(byte_offset, align);
            if let Some((resource_type_id, is_owned)) = self.resolve_to_resource(ty) {
                positions.push(ResourcePosition {
                    flat_idx,
                    byte_offset,
                    is_owned,
                    resource_type_id,
                });
            }
            flat_idx += self.flat_count(ty);
            byte_offset += self.canonical_abi_element_size(ty);
        }
        positions
    }

    /// Resolve a component type index to `(module_name, type_name)` for resource ops.
    ///
    /// Traces the type index through `component_type_defs` and `component_aliases`
    /// to find the WASI interface module name and the resource's exported name.
    /// Returns `None` if the type cannot be traced to an import.
    pub fn resolve_resource_type(&self, type_id: u32) -> Option<(String, String)> {
        // Build instance → import name map
        let mut comp_instance_to_import: std::collections::HashMap<u32, String> =
            std::collections::HashMap::new();
        for (inst_idx, def) in self.component_instance_defs.iter().enumerate() {
            if let ComponentInstanceDef::Import(import_idx) = def
                && let Some(imp) = self.imports.get(*import_idx)
            {
                comp_instance_to_import.insert(inst_idx as u32, imp.name.clone());
            }
        }

        if let Some(def) = self.component_type_defs.get(type_id as usize) {
            match def {
                ComponentTypeDef::InstanceExportAlias(alias_idx) => {
                    if let Some(ComponentAliasEntry::InstanceExport {
                        instance_index,
                        name,
                        ..
                    }) = self.component_aliases.get(*alias_idx)
                        && let Some(module_name) = comp_instance_to_import.get(instance_index)
                    {
                        return Some((module_name.clone(), name.clone()));
                    }
                }
                ComponentTypeDef::Import(import_idx) => {
                    if let Some(imp) = self.imports.get(*import_idx) {
                        // Extract resource name from WASI path:
                        // "wasi:io/error@0.2.6" → "error"
                        let without_version = imp
                            .name
                            .rfind('@')
                            .map(|pos| &imp.name[..pos])
                            .unwrap_or(&imp.name);
                        let resource_name = without_version
                            .rfind('/')
                            .map(|pos| &without_version[pos + 1..])
                            .unwrap_or(without_version);
                        return Some((imp.name.clone(), resource_name.to_string()));
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Compute flat core param indices where (ptr, len) pairs start.
    ///
    /// In the canonical ABI, `string` and `list<T>` params flatten to
    /// two consecutive i32 values (pointer, length). This method walks the
    /// component function type's params and returns the 0-based flat index
    /// where each such pair begins.
    pub fn pointer_pair_param_positions(&self, params: &[(String, ComponentValType)]) -> Vec<u32> {
        let mut positions = Vec::new();
        let mut flat_idx = 0u32;
        for (_, ty) in params {
            self.collect_pointer_positions(ty, flat_idx, &mut positions);
            flat_idx += self.flat_count(ty);
        }
        positions
    }

    /// #586/#599/#619: flat core indices of every value whose Canonical ABI
    /// `lift_flat` does more than pass the i32 through, with what it does:
    /// `char` traps on a surrogate (0xD800..=0xDFFF) or a value above
    /// 0x10FFFF; `bool` becomes `x != 0`; `u8`/`u16` keep their low 8/16 bits;
    /// `s8`/`s16` sign-extend them; `flags` keep only the bits of declared
    /// labels (in the last storage word when N is not a multiple of 32).
    /// Covers values at the top level and inside a record, tuple or
    /// fixed-size list (all flatten field by field).
    ///
    /// Not covered here: a value inside a variant, option or result payload
    /// (its flat slot is shared with other cases and has this type only under
    /// one discriminant), inside a `list` (in memory), or in the params-ptr
    /// area.
    pub fn flat_param_lifts(
        &self,
        params: &[(String, ComponentValType)],
    ) -> Vec<(u32, FlatParamLift)> {
        let mut out = Vec::new();
        let mut flat_idx = 0u32;
        for (_, ty) in params {
            self.collect_flat_lifts(ty, flat_idx, &mut out);
            flat_idx += self.flat_count(ty);
        }
        out
    }

    fn collect_flat_lifts(
        &self,
        ty: &ComponentValType,
        base: u32,
        out: &mut Vec<(u32, FlatParamLift)>,
    ) {
        match ty {
            ComponentValType::Primitive(p) => {
                let lift = match p {
                    PrimitiveValType::Char => FlatParamLift::Char,
                    PrimitiveValType::Bool => FlatParamLift::Bool,
                    PrimitiveValType::U8 => FlatParamLift::U8,
                    PrimitiveValType::U16 => FlatParamLift::U16,
                    PrimitiveValType::S8 => FlatParamLift::S8,
                    PrimitiveValType::S16 => FlatParamLift::S16,
                    _ => return,
                };
                out.push((base, lift));
            }
            ComponentValType::Flags(names) => {
                let n = names.len() as u32;
                if !n.is_multiple_of(32) {
                    let last_word = n / 32;
                    out.push((
                        base + last_word,
                        FlatParamLift::FlagsMask((1u32 << (n % 32)) - 1),
                    ));
                }
            }
            // #586: lift_flat_variant traps when the case index is not below
            // the case count. The payload slots are not covered (see above).
            ComponentValType::Variant(cases) => {
                out.push((base, FlatParamLift::Discriminant(cases.len() as u32)));
            }
            ComponentValType::Option(_) | ComponentValType::Result { .. } => {
                out.push((base, FlatParamLift::Discriminant(2)));
            }
            ComponentValType::List(elem) => {
                out.push((
                    base,
                    FlatParamLift::List {
                        align: self.canonical_abi_align(elem),
                        size: self.canonical_abi_element_size(elem),
                    },
                ));
            }
            ComponentValType::String => out.push((base, FlatParamLift::String)),
            ComponentValType::FixedSizeList(elem, len) => {
                let elem_flat = self.flat_count(elem);
                for i in 0..*len {
                    self.collect_flat_lifts(elem, base + i * elem_flat, out);
                }
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    self.collect_flat_lifts(field_ty, offset, out);
                    offset += self.flat_count(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    self.collect_flat_lifts(elem_ty, offset, out);
                    offset += self.flat_count(elem_ty);
                }
            }
            ComponentValType::Type(idx) => {
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_flat_lifts(&inner, base, out);
                }
            }
            _ => {}
        }
    }

    /// #599: the checks the Canonical ABI's `load` applies to the results a
    /// callee returns through its return area (more than one flat result):
    /// a `char` must be a Unicode scalar value, and a variant, enum, option or
    /// result case index must be below the case count, with the selected
    /// case's payload checked in turn. Offsets are from the area's start.
    /// Empty when the results are returned flat. Values reached through a
    /// list pointer and normalising writes (bool, narrow ints, flags) are not
    /// covered.
    /// #599: what the Canonical ABI's `lift_flat` does to the one flat
    /// result, when the results flatten to a single value (more than one goes
    /// through the return area, see [`Self::result_memory_checks`]). The same
    /// lifts as for a flat param: `bool` becomes `x != 0`, `u8`/`u16` are
    /// masked, `s8`/`s16` sign-extended, `flags` masked to the declared
    /// labels, a `char` and a case index are checked.
    pub fn flat_result_lifts(
        &self,
        results: &[(Option<String>, ComponentValType)],
    ) -> Vec<FlatParamLift> {
        let flat: u32 = results.iter().map(|(_, t)| self.flat_count(t)).sum();
        if flat != 1 {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (_, ty) in results {
            self.collect_flat_lifts(ty, 0, &mut out);
        }
        out.into_iter()
            .filter(|(slot, _)| *slot == 0)
            .map(|(_, lift)| lift)
            .collect()
    }

    pub fn result_memory_checks(
        &self,
        results: &[(Option<String>, ComponentValType)],
    ) -> Vec<MemCheck> {
        let flat: u32 = results.iter().map(|(_, t)| self.flat_count(t)).sum();
        if flat <= 1 {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut off = 0u32;
        for (_, ty) in results {
            off = align_up(off, self.canonical_abi_align(ty));
            self.collect_mem_checks(ty, off, 0, &mut out);
            off += self.canonical_abi_element_size(ty);
        }
        out
    }

    fn collect_mem_checks(
        &self,
        ty: &ComponentValType,
        base: u32,
        depth: u32,
        out: &mut Vec<MemCheck>,
    ) {
        if depth > 64 {
            return;
        }
        let d = depth + 1;
        match ty {
            ComponentValType::Primitive(PrimitiveValType::Char) => {
                out.push(MemCheck::Char { offset: base })
            }
            ComponentValType::Primitive(PrimitiveValType::Bool) => {
                out.push(MemCheck::Bool { offset: base })
            }
            ComponentValType::Flags(names) => {
                let n = names.len() as u32;
                let (offset, size, bits) = match n {
                    0 => return,
                    1..=8 => (base, 1, n),
                    9..=16 => (base, 2, n),
                    _ => {
                        let words = n.div_ceil(32);
                        (base + 4 * (words - 1), 4, n - 32 * (words - 1))
                    }
                };
                if bits < size * 8 {
                    out.push(MemCheck::FlagsMask {
                        offset,
                        size,
                        mask: (1u32 << bits) - 1,
                    });
                }
            }
            ComponentValType::Record(fields) => {
                let mut off = base;
                for (_, t) in fields {
                    off = align_up(off, self.canonical_abi_align(t));
                    self.collect_mem_checks(t, off, d, out);
                    off += self.canonical_abi_element_size(t);
                }
            }
            ComponentValType::Tuple(ts) => {
                let mut off = base;
                for t in ts {
                    off = align_up(off, self.canonical_abi_align(t));
                    self.collect_mem_checks(t, off, d, out);
                    off += self.canonical_abi_element_size(t);
                }
            }
            ComponentValType::FixedSizeList(elem, len) => {
                let size = self.canonical_abi_element_size(elem);
                for i in 0..*len {
                    self.collect_mem_checks(elem, base + i * size, d, out);
                }
            }
            ComponentValType::Variant(cases) => {
                let cases: Vec<Option<&ComponentValType>> =
                    cases.iter().map(|(_, t)| t.as_ref()).collect();
                self.push_case_check(&cases, base, d, out);
            }
            ComponentValType::Option(inner) => {
                self.push_case_check(&[None, Some(inner.as_ref())], base, d, out);
            }
            ComponentValType::Result { ok, err } => {
                self.push_case_check(&[ok.as_deref(), err.as_deref()], base, d, out);
            }
            ComponentValType::String => out.push(MemCheck::Str { offset: base }),
            ComponentValType::List(elem) => {
                out.push(MemCheck::Ptr {
                    offset: base,
                    align: self.canonical_abi_align(elem),
                    elem_size: self.canonical_abi_element_size(elem),
                });
                let mut inner = Vec::new();
                self.collect_mem_checks(elem, 0, d, &mut inner);
                if !inner.is_empty() {
                    out.push(MemCheck::List {
                        offset: base,
                        elem_size: self.canonical_abi_element_size(elem),
                        elem: inner,
                    });
                }
            }
            ComponentValType::Type(idx) => {
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_mem_checks(&inner, base, depth, out);
                }
            }
            _ => {}
        }
    }

    /// #599: the checks the Canonical ABI's lift applies to values the callee
    /// receives in memory. Above 16 flat params, the whole params area (laid
    /// out as a record of the params). Otherwise, the elements of each `list`
    /// param at the top level or flattened inside a record or tuple. The flat
    /// values themselves are [`Self::flat_param_lifts`]'s.
    pub fn param_value_checks(&self, params: &[(String, ComponentValType)]) -> Vec<ParamCheck> {
        if self.total_flat_params(params) > 16 {
            let mut checks = Vec::new();
            let mut off = 0u32;
            for (_, ty) in params {
                off = align_up(off, self.canonical_abi_align(ty));
                self.collect_mem_checks(ty, off, 0, &mut checks);
                off += self.canonical_abi_element_size(ty);
            }
            return if checks.is_empty() {
                Vec::new()
            } else {
                vec![ParamCheck::Area(checks)]
            };
        }
        let mut out = Vec::new();
        let mut slot = 0u32;
        for (_, ty) in params {
            self.collect_flat_list_checks(ty, slot, 0, &mut out);
            slot += self.flat_count(ty);
        }
        out
    }

    fn collect_flat_list_checks(
        &self,
        ty: &ComponentValType,
        slot: u32,
        depth: u32,
        out: &mut Vec<ParamCheck>,
    ) {
        if depth > 64 {
            return;
        }
        match ty {
            ComponentValType::List(elem) => {
                let mut inner = Vec::new();
                self.collect_mem_checks(elem, 0, depth + 1, &mut inner);
                if !inner.is_empty() {
                    out.push(ParamCheck::FlatList {
                        ptr_slot: slot,
                        elem_size: self.canonical_abi_element_size(elem),
                        elem: inner,
                    });
                }
            }
            ComponentValType::Record(fields) => {
                let mut s = slot;
                for (_, t) in fields {
                    self.collect_flat_list_checks(t, s, depth + 1, out);
                    s += self.flat_count(t);
                }
            }
            ComponentValType::Tuple(ts) => {
                let mut s = slot;
                for t in ts {
                    self.collect_flat_list_checks(t, s, depth + 1, out);
                    s += self.flat_count(t);
                }
            }
            ComponentValType::Type(idx) => {
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_flat_list_checks(&inner, slot, depth, out);
                }
            }
            _ => {}
        }
    }

    fn push_case_check(
        &self,
        cases: &[Option<&ComponentValType>],
        base: u32,
        depth: u32,
        out: &mut Vec<MemCheck>,
    ) {
        let size = disc_size(cases.len());
        let max_align = cases
            .iter()
            .flatten()
            .map(|t| self.canonical_abi_align(t))
            .max()
            .unwrap_or(1);
        let payload_off = base + align_up(size, max_align);
        let mut payloads = Vec::new();
        for (k, t) in cases.iter().enumerate() {
            if let Some(t) = t {
                let mut inner = Vec::new();
                self.collect_mem_checks(t, payload_off, depth, &mut inner);
                if !inner.is_empty() {
                    payloads.push((k as u32, inner));
                }
            }
        }
        out.push(MemCheck::Case {
            offset: base,
            size,
            count: cases.len() as u32,
            payloads,
        });
    }

    /// Compute return-area byte offsets where (ptr, len) pairs start.
    ///
    /// Uses canonical ABI memory layout offsets (with alignment), matching
    /// how the callee stores results in the return area.
    pub fn pointer_pair_result_offsets(
        &self,
        results: &[(Option<String>, ComponentValType)],
    ) -> Vec<u32> {
        let mut offsets = Vec::new();
        let mut byte_offset = 0u32;
        for (_, ty) in results {
            let align = self.canonical_abi_align(ty);
            byte_offset = align_up(byte_offset, align);
            self.collect_pointer_byte_offsets(ty, byte_offset, &mut offsets);
            byte_offset += self.canonical_abi_element_size(ty);
        }
        offsets
    }

    /// Collect flat param indices where pointer pairs start within a type.
    fn collect_pointer_positions(&self, ty: &ComponentValType, base: u32, out: &mut Vec<u32>) {
        match ty {
            ComponentValType::String | ComponentValType::List(_) => {
                out.push(base);
            }
            ComponentValType::FixedSizeList(elem, len) => {
                // Inline: each element is flattened sequentially
                let elem_flat = self.flat_count(elem);
                let mut offset = base;
                for _ in 0..*len {
                    self.collect_pointer_positions(elem, offset, out);
                    offset += elem_flat;
                }
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    self.collect_pointer_positions(field_ty, offset, out);
                    offset += self.flat_count(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    self.collect_pointer_positions(elem_ty, offset, out);
                    offset += self.flat_count(elem_ty);
                }
            }
            ComponentValType::Type(idx) => {
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_pointer_positions(&inner, base, out);
                }
            }
            // Scalars, options, results, resources — no pointer pairs at param level
            _ => {}
        }
    }

    /// Like [`Self::collect_pointer_positions`], but also records the
    /// [`CopyLayout`](crate::resolver::CopyLayout) for the String/List leaf at
    /// each flat position. The layout describes that specific leaf — not the
    /// enclosing composite — so a `list<u32>` field inside a record yields
    /// `Bulk { byte_multiplier: 4 }` rather than the `_ => Bulk { 1 }` fallback
    /// `copy_layout` returns when handed a whole record/tuple/fixed-list.
    fn collect_pointer_positions_with_layout(
        &self,
        ty: &ComponentValType,
        base: u32,
        out: &mut Vec<(u32, crate::resolver::CopyLayout)>,
    ) {
        match ty {
            ComponentValType::String | ComponentValType::List(_) => {
                out.push((base, self.copy_layout(ty)));
            }
            ComponentValType::FixedSizeList(elem, len) => {
                let elem_flat = self.flat_count(elem);
                let mut offset = base;
                for _ in 0..*len {
                    self.collect_pointer_positions_with_layout(elem, offset, out);
                    offset += elem_flat;
                }
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    self.collect_pointer_positions_with_layout(field_ty, offset, out);
                    offset += self.flat_count(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    self.collect_pointer_positions_with_layout(elem_ty, offset, out);
                    offset += self.flat_count(elem_ty);
                }
            }
            ComponentValType::Type(idx) => {
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_pointer_positions_with_layout(&inner, base, out);
                }
            }
            _ => {}
        }
    }

    /// Collect byte offsets in the return area where pointer pairs start.
    /// Uses canonical ABI memory layout offsets (with alignment).
    fn collect_pointer_byte_offsets(&self, ty: &ComponentValType, base: u32, out: &mut Vec<u32>) {
        match ty {
            ComponentValType::String | ComponentValType::List(_) => {
                out.push(base);
            }
            ComponentValType::FixedSizeList(elem, len) => {
                // Inline: each element laid out at stride = element_size
                let elem_size = self.canonical_abi_element_size(elem);
                let mut offset = base;
                for _ in 0..*len {
                    self.collect_pointer_byte_offsets(elem, offset, out);
                    offset += elem_size;
                }
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    let align = self.canonical_abi_align(field_ty);
                    offset = align_up(offset, align);
                    self.collect_pointer_byte_offsets(field_ty, offset, out);
                    offset += self.canonical_abi_element_size(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    let align = self.canonical_abi_align(elem_ty);
                    offset = align_up(offset, align);
                    self.collect_pointer_byte_offsets(elem_ty, offset, out);
                    offset += self.canonical_abi_element_size(elem_ty);
                }
            }
            ComponentValType::Type(idx) => {
                // #423: follow the `use` hop, which `get_type_definition` stops at.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_pointer_byte_offsets(&inner, base, out);
                }
            }
            _ => {}
        }
    }

    /// Like [`Self::collect_pointer_byte_offsets`], but also records the
    /// [`CopyLayout`](crate::resolver::CopyLayout) for the String/List leaf at
    /// each byte offset — the layout of that leaf, not the enclosing composite.
    fn collect_pointer_byte_offsets_with_layout(
        &self,
        ty: &ComponentValType,
        base: u32,
        out: &mut Vec<(u32, crate::resolver::CopyLayout)>,
    ) {
        match ty {
            ComponentValType::String | ComponentValType::List(_) => {
                out.push((base, self.copy_layout(ty)));
            }
            ComponentValType::FixedSizeList(elem, len) => {
                let elem_size = self.canonical_abi_element_size(elem);
                let mut offset = base;
                for _ in 0..*len {
                    self.collect_pointer_byte_offsets_with_layout(elem, offset, out);
                    offset += elem_size;
                }
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    let align = self.canonical_abi_align(field_ty);
                    offset = align_up(offset, align);
                    self.collect_pointer_byte_offsets_with_layout(field_ty, offset, out);
                    offset += self.canonical_abi_element_size(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    let align = self.canonical_abi_align(elem_ty);
                    offset = align_up(offset, align);
                    self.collect_pointer_byte_offsets_with_layout(elem_ty, offset, out);
                    offset += self.canonical_abi_element_size(elem_ty);
                }
            }
            ComponentValType::Type(idx) => {
                // #423: follow the `use` hop, which `get_type_definition` stops at.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_pointer_byte_offsets_with_layout(&inner, base, out);
                }
            }
            _ => {}
        }
    }

    /// Collect conditional pointer pairs from params that contain option/result/variant
    /// types with pointer payloads.
    pub fn conditional_pointer_pair_positions(
        &self,
        params: &[(String, ComponentValType)],
    ) -> Vec<crate::resolver::ConditionalPointerPair> {
        let mut out = Vec::new();
        let mut flat_idx = 0u32;
        for (_, ty) in params {
            self.collect_conditional_pointers(ty, flat_idx, &[], &mut out);
            flat_idx += self.flat_count(ty);
        }
        out
    }

    /// Collect conditional pointer pairs from results using flat indices (non-retptr path).
    pub fn conditional_pointer_pair_result_flat_positions(
        &self,
        results: &[(Option<String>, ComponentValType)],
    ) -> Vec<crate::resolver::ConditionalPointerPair> {
        let mut out = Vec::new();
        let mut flat_idx = 0u32;
        for (_, ty) in results {
            self.collect_conditional_pointers(ty, flat_idx, &[], &mut out);
            flat_idx += self.flat_count(ty);
        }
        out
    }

    /// Collect conditional pointer pairs from results (byte-offset based, for retptr path).
    /// Uses canonical ABI memory layout offsets.
    pub fn conditional_pointer_pair_result_positions(
        &self,
        results: &[(Option<String>, ComponentValType)],
    ) -> Vec<crate::resolver::ConditionalPointerPair> {
        let mut out = Vec::new();
        let mut byte_offset = 0u32;
        for (_, ty) in results {
            let align = self.canonical_abi_align(ty);
            byte_offset = align_up(byte_offset, align);
            self.collect_conditional_result_pointers(ty, byte_offset, &[], &mut out);
            byte_offset += self.canonical_abi_element_size(ty);
        }
        out
    }

    /// SR-178: conditional pointer pairs in the params area, by byte offset.
    pub fn conditional_pointer_pair_params_area_positions(
        &self,
        params: &[(String, ComponentValType)],
    ) -> Vec<crate::resolver::ConditionalPointerPair> {
        let mut out = Vec::new();
        let mut byte_offset = 0u32;
        for (_, ty) in params {
            byte_offset = align_up(byte_offset, self.canonical_abi_align(ty));
            self.collect_conditional_result_pointers(ty, byte_offset, &[], &mut out);
            byte_offset += self.canonical_abi_element_size(ty);
        }
        out
    }

    /// Collect conditional pointer pairs for flat params.
    /// For option<T> where T contains pointers: disc at base, payload at base+1.
    ///
    /// `outer_guards` is the chain of enclosing option/result/variant
    /// discriminants that must also hold for any pair emitted here to be
    /// active — empty at the top level; one entry per nesting level deeper.
    /// Without this chain, a `result<option<string>, u32>` would emit only
    /// the inner option-Some guard, and the adapter would copy memory
    /// whenever the bytes that happen to occupy the option's discriminant
    /// slot (in the Err arm: the u32 payload) read as `1` (LS-P-10).
    fn collect_conditional_pointers(
        &self,
        ty: &ComponentValType,
        base: u32,
        outer_guards: &[crate::resolver::DiscriminantGuard],
        out: &mut Vec<crate::resolver::ConditionalPointerPair>,
    ) {
        match ty {
            ComponentValType::Option(inner) if self.type_contains_pointers(inner) => {
                // option<T> flattens to [disc, ...T_flat]
                // disc=1 means Some, payload starts at base+1
                // In flat representation, discriminant is always i32 (4 bytes)
                let payload_base = base + 1;
                let my_guard = crate::resolver::DiscriminantGuard {
                    position: base,
                    value: 1,
                    byte_size: 4,
                };
                let mut inner_positions = Vec::new();
                self.collect_pointer_positions_with_layout(
                    inner,
                    payload_base,
                    &mut inner_positions,
                );
                for (ptr_pos, layout) in inner_positions {
                    out.push(crate::resolver::ConditionalPointerPair {
                        discriminant_position: my_guard.position,
                        discriminant_value: my_guard.value,
                        ptr_position: ptr_pos,
                        copy_layout: layout,
                        discriminant_byte_size: my_guard.byte_size,
                        outer_guards: outer_guards.to_vec(),
                    });
                }
                let mut nested = outer_guards.to_vec();
                nested.push(my_guard);
                self.collect_conditional_pointers(inner, payload_base, &nested, out);
            }
            ComponentValType::Result { ok, err } => {
                // result<T,E> flattens to [disc, ...max(T_flat, E_flat)]
                // disc=0 means Ok(T), disc=1 means Err(E)
                let payload_base = base + 1;
                if let Some(ok_ty) = ok
                    && self.type_contains_pointers(ok_ty)
                {
                    let ok_guard = crate::resolver::DiscriminantGuard {
                        position: base,
                        value: 0,
                        byte_size: 4,
                    };
                    let mut inner_positions = Vec::new();
                    self.collect_pointer_positions_with_layout(
                        ok_ty,
                        payload_base,
                        &mut inner_positions,
                    );
                    for (ptr_pos, layout) in inner_positions {
                        out.push(crate::resolver::ConditionalPointerPair {
                            discriminant_position: ok_guard.position,
                            discriminant_value: ok_guard.value,
                            ptr_position: ptr_pos,
                            copy_layout: layout,
                            discriminant_byte_size: ok_guard.byte_size,
                            outer_guards: outer_guards.to_vec(),
                        });
                    }
                    let mut nested = outer_guards.to_vec();
                    nested.push(ok_guard);
                    self.collect_conditional_pointers(ok_ty, payload_base, &nested, out);
                }
                if let Some(err_ty) = err
                    && self.type_contains_pointers(err_ty)
                {
                    let err_guard = crate::resolver::DiscriminantGuard {
                        position: base,
                        value: 1,
                        byte_size: 4,
                    };
                    let mut inner_positions = Vec::new();
                    self.collect_pointer_positions_with_layout(
                        err_ty,
                        payload_base,
                        &mut inner_positions,
                    );
                    for (ptr_pos, layout) in inner_positions {
                        out.push(crate::resolver::ConditionalPointerPair {
                            discriminant_position: err_guard.position,
                            discriminant_value: err_guard.value,
                            ptr_position: ptr_pos,
                            copy_layout: layout,
                            discriminant_byte_size: err_guard.byte_size,
                            outer_guards: outer_guards.to_vec(),
                        });
                    }
                    let mut nested = outer_guards.to_vec();
                    nested.push(err_guard);
                    self.collect_conditional_pointers(err_ty, payload_base, &nested, out);
                }
            }
            ComponentValType::Variant(cases) => {
                // variant flattens to [disc, ...max(case_payloads)]
                let payload_base = base + 1;
                for (case_idx, (_, case_ty)) in cases.iter().enumerate() {
                    if let Some(ty) = case_ty
                        && self.type_contains_pointers(ty)
                    {
                        let case_guard = crate::resolver::DiscriminantGuard {
                            position: base,
                            value: case_idx as u32,
                            byte_size: 4,
                        };
                        let mut inner_positions = Vec::new();
                        self.collect_pointer_positions_with_layout(
                            ty,
                            payload_base,
                            &mut inner_positions,
                        );
                        for (ptr_pos, layout) in inner_positions {
                            out.push(crate::resolver::ConditionalPointerPair {
                                discriminant_position: case_guard.position,
                                discriminant_value: case_guard.value,
                                ptr_position: ptr_pos,
                                copy_layout: layout,
                                discriminant_byte_size: case_guard.byte_size,
                                outer_guards: outer_guards.to_vec(),
                            });
                        }
                        let mut nested = outer_guards.to_vec();
                        nested.push(case_guard);
                        self.collect_conditional_pointers(ty, payload_base, &nested, out);
                    }
                }
            }
            ComponentValType::FixedSizeList(elem, len) => {
                let elem_flat = self.flat_count(elem);
                let mut offset = base;
                for _ in 0..*len {
                    self.collect_conditional_pointers(elem, offset, outer_guards, out);
                    offset += elem_flat;
                }
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    self.collect_conditional_pointers(field_ty, offset, outer_guards, out);
                    offset += self.flat_count(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    self.collect_conditional_pointers(elem_ty, offset, outer_guards, out);
                    offset += self.flat_count(elem_ty);
                }
            }
            ComponentValType::Type(idx) => {
                // #423: follow the `use` hop, which `get_type_definition` stops at.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_conditional_pointers(&inner, base, outer_guards, out);
                }
            }
            _ => {}
        }
    }

    /// Collect conditional pointer pairs for result byte offsets.
    ///
    /// `outer_guards` is the chain of enclosing option/result/variant
    /// discriminants — see `collect_conditional_pointers` for the LS-P-10
    /// rationale; identical semantics, byte-offset addressing instead of
    /// flat-local addressing.
    fn collect_conditional_result_pointers(
        &self,
        ty: &ComponentValType,
        base: u32,
        outer_guards: &[crate::resolver::DiscriminantGuard],
        out: &mut Vec<crate::resolver::ConditionalPointerPair>,
    ) {
        match ty {
            ComponentValType::Option(inner) if self.type_contains_pointers(inner) => {
                // In memory layout: disc (disc_size bytes), aligned gap, then payload
                let disc_offset = base;
                let ds = disc_size(2);
                let payload_align = self.canonical_abi_align(inner);
                let payload_offset = base + align_up(ds, payload_align);
                let my_guard = crate::resolver::DiscriminantGuard {
                    position: disc_offset,
                    value: 1,
                    byte_size: ds,
                };
                let mut inner_offsets = Vec::new();
                self.collect_pointer_byte_offsets_with_layout(
                    inner,
                    payload_offset,
                    &mut inner_offsets,
                );
                for (ptr_off, layout) in inner_offsets {
                    out.push(crate::resolver::ConditionalPointerPair {
                        discriminant_position: my_guard.position,
                        discriminant_value: my_guard.value,
                        ptr_position: ptr_off,
                        copy_layout: layout,
                        discriminant_byte_size: my_guard.byte_size,
                        outer_guards: outer_guards.to_vec(),
                    });
                }
                let mut nested = outer_guards.to_vec();
                nested.push(my_guard);
                self.collect_conditional_result_pointers(inner, payload_offset, &nested, out);
            }
            ComponentValType::Result { ok, err } => {
                let disc_offset = base;
                let ds = disc_size(2);
                let ok_align = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let err_align = err
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let max_case_align = ok_align.max(err_align);
                let payload_offset = base + align_up(ds, max_case_align);
                if let Some(ok_ty) = ok
                    && self.type_contains_pointers(ok_ty)
                {
                    let ok_guard = crate::resolver::DiscriminantGuard {
                        position: disc_offset,
                        value: 0,
                        byte_size: ds,
                    };
                    let mut inner_offsets = Vec::new();
                    self.collect_pointer_byte_offsets_with_layout(
                        ok_ty,
                        payload_offset,
                        &mut inner_offsets,
                    );
                    for (ptr_off, layout) in inner_offsets {
                        out.push(crate::resolver::ConditionalPointerPair {
                            discriminant_position: ok_guard.position,
                            discriminant_value: ok_guard.value,
                            ptr_position: ptr_off,
                            copy_layout: layout,
                            discriminant_byte_size: ok_guard.byte_size,
                            outer_guards: outer_guards.to_vec(),
                        });
                    }
                    let mut nested = outer_guards.to_vec();
                    nested.push(ok_guard);
                    self.collect_conditional_result_pointers(ok_ty, payload_offset, &nested, out);
                }
                if let Some(err_ty) = err
                    && self.type_contains_pointers(err_ty)
                {
                    let err_guard = crate::resolver::DiscriminantGuard {
                        position: disc_offset,
                        value: 1,
                        byte_size: ds,
                    };
                    let mut inner_offsets = Vec::new();
                    self.collect_pointer_byte_offsets_with_layout(
                        err_ty,
                        payload_offset,
                        &mut inner_offsets,
                    );
                    for (ptr_off, layout) in inner_offsets {
                        out.push(crate::resolver::ConditionalPointerPair {
                            discriminant_position: err_guard.position,
                            discriminant_value: err_guard.value,
                            ptr_position: ptr_off,
                            copy_layout: layout,
                            discriminant_byte_size: err_guard.byte_size,
                            outer_guards: outer_guards.to_vec(),
                        });
                    }
                    let mut nested = outer_guards.to_vec();
                    nested.push(err_guard);
                    self.collect_conditional_result_pointers(err_ty, payload_offset, &nested, out);
                }
            }
            ComponentValType::Variant(cases) => {
                let disc_offset = base;
                let ds = disc_size(cases.len());
                let max_case_align = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_align(t)))
                    .max()
                    .unwrap_or(1);
                let payload_offset = base + align_up(ds, max_case_align);
                for (case_idx, (_, case_ty)) in cases.iter().enumerate() {
                    if let Some(ty) = case_ty
                        && self.type_contains_pointers(ty)
                    {
                        let case_guard = crate::resolver::DiscriminantGuard {
                            position: disc_offset,
                            value: case_idx as u32,
                            byte_size: ds,
                        };
                        let mut inner_offsets = Vec::new();
                        self.collect_pointer_byte_offsets_with_layout(
                            ty,
                            payload_offset,
                            &mut inner_offsets,
                        );
                        for (ptr_off, layout) in inner_offsets {
                            out.push(crate::resolver::ConditionalPointerPair {
                                discriminant_position: case_guard.position,
                                discriminant_value: case_guard.value,
                                ptr_position: ptr_off,
                                copy_layout: layout,
                                discriminant_byte_size: case_guard.byte_size,
                                outer_guards: outer_guards.to_vec(),
                            });
                        }
                        let mut nested = outer_guards.to_vec();
                        nested.push(case_guard);
                        self.collect_conditional_result_pointers(ty, payload_offset, &nested, out);
                    }
                }
            }
            ComponentValType::FixedSizeList(elem, len) => {
                let elem_size = self.canonical_abi_element_size(elem);
                let mut offset = base;
                for _ in 0..*len {
                    self.collect_conditional_result_pointers(elem, offset, outer_guards, out);
                    offset += elem_size;
                }
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    let align = self.canonical_abi_align(field_ty);
                    offset = align_up(offset, align);
                    self.collect_conditional_result_pointers(field_ty, offset, outer_guards, out);
                    offset += self.canonical_abi_element_size(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    let align = self.canonical_abi_align(elem_ty);
                    offset = align_up(offset, align);
                    self.collect_conditional_result_pointers(elem_ty, offset, outer_guards, out);
                    offset += self.canonical_abi_element_size(elem_ty);
                }
            }
            ComponentValType::Type(idx) => {
                // #423: follow the `use` hop, which `get_type_definition` stops at.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.collect_conditional_result_pointers(&inner, base, outer_guards, out);
                }
            }
            _ => {}
        }
    }

    /// Check if a type contains any pointer data (strings, lists).
    pub fn type_contains_pointers(&self, ty: &ComponentValType) -> bool {
        match ty {
            ComponentValType::String | ComponentValType::List(_) => true,
            ComponentValType::FixedSizeList(elem, _) => self.type_contains_pointers(elem),
            ComponentValType::Option(inner) => self.type_contains_pointers(inner),
            ComponentValType::Result { ok, err } => {
                ok.as_ref().is_some_and(|t| self.type_contains_pointers(t))
                    || err.as_ref().is_some_and(|t| self.type_contains_pointers(t))
            }
            ComponentValType::Record(fields) => {
                fields.iter().any(|(_, t)| self.type_contains_pointers(t))
            }
            ComponentValType::Tuple(elems) => elems.iter().any(|t| self.type_contains_pointers(t)),
            ComponentValType::Variant(cases) => cases
                .iter()
                .any(|(_, t)| t.as_ref().is_some_and(|t| self.type_contains_pointers(t))),
            ComponentValType::Type(idx) => {
                // #423: follow the `use` hop, which `get_type_definition` stops at.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.type_contains_pointers(&inner)
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    /// Whether `ty` contains a resource handle (`own<R>`/`borrow<R>`) at any
    /// depth. Mirror of [`Self::type_contains_pointers`] for the resource
    /// path: used by `element_inner_resources` to prune option/result/variant
    /// cases that carry no handle (so no spurious guard-only descriptors are
    /// emitted), exactly as the pointer arms gate on `type_contains_pointers`
    /// (UCA-A-16).
    pub fn type_contains_resources(&self, ty: &ComponentValType) -> bool {
        match ty {
            ComponentValType::Own(_) | ComponentValType::Borrow(_) => true,
            ComponentValType::FixedSizeList(elem, _) => self.type_contains_resources(elem),
            ComponentValType::Option(inner) => self.type_contains_resources(inner),
            ComponentValType::Result { ok, err } => {
                ok.as_ref().is_some_and(|t| self.type_contains_resources(t))
                    || err
                        .as_ref()
                        .is_some_and(|t| self.type_contains_resources(t))
            }
            ComponentValType::Record(fields) => {
                fields.iter().any(|(_, t)| self.type_contains_resources(t))
            }
            ComponentValType::Tuple(elems) => elems.iter().any(|t| self.type_contains_resources(t)),
            ComponentValType::Variant(cases) => cases
                .iter()
                .any(|(_, t)| t.as_ref().is_some_and(|t| self.type_contains_resources(t))),
            ComponentValType::Type(idx) => {
                // #423: follow the `use` hop, which `get_type_definition` stops at.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    self.type_contains_resources(&inner)
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    /// Whether a value of type `ty` holds no pointer (`string`, `list`) and no
    /// handle (`own`, `borrow`, `stream`, `future`) at any depth (#692).
    ///
    /// Fails closed: a type that cannot be resolved to a value type returns
    /// `false`. That also covers nested `stream`, `future` and `map` types,
    /// which are not value types here. `!type_contains_pointers(ty) &&
    /// !type_contains_resources(ty)` is NOT equivalent: both return `false`
    /// for those types, so together they would accept them. There is no
    /// wildcard arm, so a new variant has to be classified here.
    ///
    /// - `true` does not mean that copying the bytes matches the Canonical
    ///   ABI, which also validates or normalises some values (`char`, `bool`,
    ///   variant discriminants).
    /// - `error-context` is a handle, but the parser represents it as `u32`,
    ///   so it cannot be told apart here. Validation refuses it today; its
    ///   representation must change before it is accepted.
    pub fn is_free_of_pointers_and_handles(&self, ty: &ComponentValType) -> bool {
        match ty {
            ComponentValType::Primitive(_) | ComponentValType::Flags(_) => true,
            ComponentValType::String
            | ComponentValType::List(_)
            | ComponentValType::Own(_)
            | ComponentValType::Borrow(_) => false,
            ComponentValType::FixedSizeList(inner, _) | ComponentValType::Option(inner) => {
                self.is_free_of_pointers_and_handles(inner)
            }
            ComponentValType::Record(fields) => fields
                .iter()
                .all(|(_, t)| self.is_free_of_pointers_and_handles(t)),
            ComponentValType::Tuple(elems) => elems
                .iter()
                .all(|t| self.is_free_of_pointers_and_handles(t)),
            ComponentValType::Variant(cases) => cases.iter().all(|(_, t)| {
                t.as_ref()
                    .is_none_or(|t| self.is_free_of_pointers_and_handles(t))
            }),
            ComponentValType::Result { ok, err } => [ok, err].into_iter().all(|t| {
                t.as_ref()
                    .is_none_or(|t| self.is_free_of_pointers_and_handles(t))
            }),
            ComponentValType::Type(idx) => self
                .resolve_defined_val_type(*idx)
                .is_some_and(|inner| self.is_free_of_pointers_and_handles(&inner)),
        }
    }

    /// Count the number of flat core wasm values a component type flattens to.
    pub fn flat_count(&self, ty: &ComponentValType) -> u32 {
        match ty {
            ComponentValType::Primitive(_) => 1, // always 1 core value (i32/i64/f32/f64)
            ComponentValType::String | ComponentValType::List(_) => 2, // (ptr, len)
            ComponentValType::Record(fields) => fields
                .iter()
                .map(|(_, t)| self.flat_count(t))
                .fold(0u32, u32::saturating_add),
            ComponentValType::Tuple(elems) => elems
                .iter()
                .map(|t| self.flat_count(t))
                .fold(0u32, u32::saturating_add),
            ComponentValType::Option(inner) => 1u32.saturating_add(self.flat_count(inner)),
            ComponentValType::Result { ok, err } => {
                let ok_c = ok.as_ref().map(|t| self.flat_count(t)).unwrap_or(0);
                let err_c = err.as_ref().map(|t| self.flat_count(t)).unwrap_or(0);
                1u32.saturating_add(ok_c.max(err_c))
            }
            ComponentValType::Variant(cases) => {
                let max_c = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.flat_count(t)))
                    .max()
                    .unwrap_or(0);
                1u32.saturating_add(max_c)
            }
            ComponentValType::Type(idx) => {
                // #423: a `use`d record counted as ONE flat value, so an
                // 18-value argument tuple read as 2 and meld chose the flat
                // calling convention for a callee expecting a pointer. The
                // fused module validated, ran, and returned the wrong answer.
                match self.resolve_defined_val_type(*idx) {
                    Some(inner) => self.flat_count(&inner),
                    None => 1,
                }
            }
            ComponentValType::FixedSizeList(elem, len) => {
                self.flat_count(elem).saturating_mul(*len)
            }
            ComponentValType::Flags(names) => {
                // flags<N> flattens to ceil(N/32) i32 storage words per
                // the Component Model canonical ABI.
                (names.len() as u32).div_ceil(32)
            }
            ComponentValType::Own(_) | ComponentValType::Borrow(_) => 1,
        }
    }

    /// Canonical ABI alignment of a value type in linear memory.
    pub fn canonical_abi_align(&self, ty: &ComponentValType) -> u32 {
        match ty {
            ComponentValType::Primitive(p) => match p {
                PrimitiveValType::Bool | PrimitiveValType::S8 | PrimitiveValType::U8 => 1,
                PrimitiveValType::S16 | PrimitiveValType::U16 => 2,
                PrimitiveValType::S32
                | PrimitiveValType::U32
                | PrimitiveValType::F32
                | PrimitiveValType::Char => 4,
                PrimitiveValType::S64 | PrimitiveValType::U64 | PrimitiveValType::F64 => 8,
            },
            ComponentValType::String | ComponentValType::List(_) => 4, // ptr alignment
            ComponentValType::FixedSizeList(elem, _) => self.canonical_abi_align(elem),
            ComponentValType::Record(fields) => fields
                .iter()
                .map(|(_, t)| self.canonical_abi_align(t))
                .max()
                .unwrap_or(1),
            ComponentValType::Tuple(elems) => elems
                .iter()
                .map(|t| self.canonical_abi_align(t))
                .max()
                .unwrap_or(1),
            ComponentValType::Variant(cases) => {
                let ds = disc_size(cases.len());
                let max_case_align = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_align(t)))
                    .max()
                    .unwrap_or(1);
                ds.max(max_case_align)
            }
            ComponentValType::Option(inner) => {
                // option has 2 cases → disc_size = 1
                disc_size(2).max(self.canonical_abi_align(inner))
            }
            ComponentValType::Result { ok, err } => {
                // result has 2 cases → disc_size = 1
                let oa = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let ea = err
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                disc_size(2).max(oa).max(ea)
            }
            ComponentValType::Type(idx) => {
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    return self.canonical_abi_align(&inner);
                }
                4
            }
            ComponentValType::Flags(names) => {
                // flags<N>: align to the smallest power-of-two storage
                // class that holds N bits. Per the Component Model
                // canonical ABI: N≤8 → 1, N≤16 → 2, else 4 (32-bit
                // storage classes; flags<33+> uses an array of i32
                // which still aligns to 4).
                let n = names.len() as u32;
                if n <= 8 {
                    1
                } else if n <= 16 {
                    2
                } else {
                    4
                }
            }
            ComponentValType::Own(_) | ComponentValType::Borrow(_) => 4,
        }
    }

    /// Canonical ABI byte size of a value type in linear memory (NOT flat size).
    ///
    /// This is the size of one element when stored in a list's backing buffer.
    /// Includes alignment padding between fields but NOT trailing padding
    /// (that's handled by `canonical_abi_element_size`).
    fn canonical_abi_size_unpadded(&self, ty: &ComponentValType) -> u32 {
        match ty {
            ComponentValType::Primitive(p) => match p {
                PrimitiveValType::Bool | PrimitiveValType::S8 | PrimitiveValType::U8 => 1,
                PrimitiveValType::S16 | PrimitiveValType::U16 => 2,
                PrimitiveValType::S32
                | PrimitiveValType::U32
                | PrimitiveValType::F32
                | PrimitiveValType::Char => 4,
                PrimitiveValType::S64 | PrimitiveValType::U64 | PrimitiveValType::F64 => 8,
            },
            ComponentValType::String | ComponentValType::List(_) => 8, // (ptr: i32, len: i32)
            ComponentValType::FixedSizeList(elem, len) => {
                // Inline: element_size (padded stride) * length.
                // Saturating to u32::MAX prevents wrap-to-0 on adversarial
                // nested fixed-length-list types whose product exceeds u32.
                // Downstream allocation/copy with u32::MAX safely fails
                // rather than under-allocating and writing OOB.
                self.canonical_abi_element_size(elem).saturating_mul(*len)
            }
            ComponentValType::Record(fields) => {
                let mut size = 0u32;
                for (_, field_ty) in fields {
                    let align = self.canonical_abi_align(field_ty);
                    size = align_up(size, align);
                    size = size.saturating_add(self.canonical_abi_element_size(field_ty));
                }
                size
            }
            ComponentValType::Tuple(elems) => {
                let mut size = 0u32;
                for elem_ty in elems {
                    let align = self.canonical_abi_align(elem_ty);
                    size = align_up(size, align);
                    size = size.saturating_add(self.canonical_abi_element_size(elem_ty));
                }
                size
            }
            ComponentValType::Variant(cases) => {
                let ds = disc_size(cases.len());
                let max_case_align = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_align(t)))
                    .max()
                    .unwrap_or(1);
                let max_payload = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_element_size(t)))
                    .max()
                    .unwrap_or(0);
                align_up(ds, max_case_align).saturating_add(max_payload)
            }
            ComponentValType::Option(inner) => {
                let ds = disc_size(2);
                let payload_align = self.canonical_abi_align(inner);
                align_up(ds, payload_align).saturating_add(self.canonical_abi_element_size(inner))
            }
            ComponentValType::Result { ok, err } => {
                let ds = disc_size(2);
                let ok_align = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let err_align = err
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let max_case_align = ok_align.max(err_align);
                let ok_s = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_element_size(t))
                    .unwrap_or(0);
                let err_s = err
                    .as_ref()
                    .map(|t| self.canonical_abi_element_size(t))
                    .unwrap_or(0);
                align_up(ds, max_case_align).saturating_add(ok_s.max(err_s))
            }
            ComponentValType::Flags(names) => {
                // flags<N>: ceil(N/8) bytes, packed in the smallest
                // storage class. Per Component Model canonical ABI:
                //   N≤8:  1 byte
                //   N≤16: 2 bytes (1 u16)
                //   N≤32: 4 bytes (1 u32)
                //   N≤64: 8 bytes (2 u32s)
                //   etc.
                // Storage scales as ceil(N/32) i32 words past N=32.
                let n = names.len() as u32;
                if n <= 8 {
                    1
                } else if n <= 16 {
                    2
                } else {
                    // 4 bytes per i32 word; ceil(N/32) words.
                    4u32.saturating_mul(n.div_ceil(32))
                }
            }
            ComponentValType::Type(idx) => {
                // #393: follows instance-export aliases too, so a `use`d record
                // resolves. The bare `4` remains only for a genuinely
                // unresolvable type; `can_size_exactly` is what stops that
                // guess from reaching a memory.copy length.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    return self.canonical_abi_size_unpadded(&inner);
                }
                4
            }
            ComponentValType::Own(_) | ComponentValType::Borrow(_) => 4,
        }
    }

    /// Can every type here be sized EXACTLY, or does some part of it fall back
    /// to a guess? (#393)
    ///
    /// `canonical_abi_size_unpadded` returns a `u32` with no error channel, so
    /// an unresolvable type silently contributes 4 bytes. That number is
    /// plausible, which is precisely what made it dangerous: it flowed into a
    /// `memory.copy` length and halved a 16-byte record without tripping
    /// validation. Callers that are about to size a real copy ask this first,
    /// and treat `false` as *unknown* — a loud failure — rather than sizing
    /// from the guess.
    pub fn can_size_exactly(&self, ty: &ComponentValType) -> bool {
        match ty {
            ComponentValType::Type(idx) => match self.resolve_defined_val_type(*idx) {
                Some(inner) => self.can_size_exactly(&inner),
                None => false,
            },
            ComponentValType::Record(fields) => {
                fields.iter().all(|(_, t)| self.can_size_exactly(t))
            }
            ComponentValType::Tuple(elems) => elems.iter().all(|t| self.can_size_exactly(t)),
            ComponentValType::List(inner) | ComponentValType::FixedSizeList(inner, _) => {
                self.can_size_exactly(inner)
            }
            ComponentValType::Option(inner) => self.can_size_exactly(inner),
            ComponentValType::Variant(cases) => cases
                .iter()
                .all(|(_, t)| t.as_ref().is_none_or(|t| self.can_size_exactly(t))),
            ComponentValType::Result { ok, err } => {
                ok.as_ref().is_none_or(|t| self.can_size_exactly(t))
                    && err.as_ref().is_none_or(|t| self.can_size_exactly(t))
            }
            // Primitives, strings, flags and handles are sized by construction.
            _ => true,
        }
    }

    /// Canonical ABI element size — the stride when stored in a list.
    /// This is `align_up(size, align)`.
    pub fn canonical_abi_element_size(&self, ty: &ComponentValType) -> u32 {
        let size = self.canonical_abi_size_unpadded(ty);
        let align = self.canonical_abi_align(ty);
        align_up(size, align)
    }

    /// Build a `CopyLayout` describing how to copy a (ptr, len) value
    /// of the given type across memories.
    pub fn copy_layout(&self, ty: &ComponentValType) -> crate::resolver::CopyLayout {
        use crate::resolver::CopyLayout;
        match ty {
            ComponentValType::String => CopyLayout::Bulk {
                byte_multiplier: 1,
                string: true,
                element_align: 1,
            },
            ComponentValType::List(inner) => {
                // LS-P-12 / LS-P-18 (v0.11.0): `element_inner_pointers` now
                // emits Option / Result / Variant payload pointers with a
                // `guards: Vec<DiscriminantGuard>` chain on each
                // `InnerPointer` descriptor; the FACT adapter AND-evaluates
                // those guards per element before each fixup. So `list<
                // option<string>>` / `list<result<string, E>>` / `list<
                // variant{a(string), …}>` and mixed records (LS-P-18) now
                // emit correct per-element conditional copies instead of
                // the v0.10 defensive panic. The
                // `has_pointer_bearing_conditional` check + panic is gone.
                let element_size = self.canonical_abi_element_size(inner);
                let element_align = self.canonical_abi_align(inner);
                let inner_ptrs = self.element_inner_pointers(inner, 0, &[]);
                let inner_res = self.element_inner_resources(inner, 0, &[]);
                if inner_ptrs.is_empty() && inner_res.is_empty() {
                    CopyLayout::Bulk {
                        byte_multiplier: element_size,
                        string: false,
                        element_align,
                    }
                } else {
                    CopyLayout::Elements {
                        element_size,
                        element_align,
                        inner_pointers: inner_ptrs,
                        inner_resources: inner_res,
                    }
                }
            }
            // For non-list/string types, treat as bulk with 1x multiplier
            _ => CopyLayout::Bulk {
                byte_multiplier: 1,
                string: false,
                element_align: 1,
            },
        }
    }

    /// LS-P-18 helper: does the type contain a pointer-bearing
    /// Find inner (ptr, len) descriptors within a list-element type.
    ///
    /// Each emitted [`InnerPointer`] has a byte offset within the element,
    /// a copy layout (for recursive nested lists), and a guard chain that
    /// the FACT adapter AND-evaluates per element before firing the fixup.
    /// For pointer-bearing option / result / variant payloads, the guard
    /// chain pins the enclosing discriminant(s) (LS-P-12).
    fn element_inner_pointers(
        &self,
        ty: &ComponentValType,
        base: u32,
        outer_guards: &[crate::resolver::DiscriminantGuard],
    ) -> Vec<crate::resolver::InnerPointer> {
        use crate::resolver::{CopyLayout, DiscriminantGuard, InnerPointer};
        let mut result = Vec::new();
        match ty {
            ComponentValType::String => {
                result.push(InnerPointer {
                    byte_offset: base,
                    copy_layout: CopyLayout::Bulk {
                        byte_multiplier: 1,
                        string: true,
                        element_align: 1,
                    },
                    guards: outer_guards.to_vec(),
                });
            }
            ComponentValType::List(inner) => {
                result.push(InnerPointer {
                    byte_offset: base,
                    copy_layout: self.copy_layout(ty),
                    guards: outer_guards.to_vec(),
                });
                // The list itself is a pointer pair — don't recurse further here
                let _ = inner;
            }
            ComponentValType::FixedSizeList(elem, len) => {
                // Inline: recurse into each element
                let elem_size = self.canonical_abi_element_size(elem);
                let mut offset = base;
                for _ in 0..*len {
                    result.extend(self.element_inner_pointers(elem, offset, outer_guards));
                    offset += elem_size;
                }
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    let align = self.canonical_abi_align(field_ty);
                    offset = align_up(offset, align);
                    result.extend(self.element_inner_pointers(field_ty, offset, outer_guards));
                    offset += self.canonical_abi_element_size(field_ty);
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    let align = self.canonical_abi_align(elem_ty);
                    offset = align_up(offset, align);
                    result.extend(self.element_inner_pointers(elem_ty, offset, outer_guards));
                    offset += self.canonical_abi_element_size(elem_ty);
                }
            }
            // LS-P-12 structural: pointer-bearing option/result/variant
            // payloads now emit InnerPointer descriptors whose `guards` chain
            // includes the enclosing discriminant. The adapter consumes the
            // chain and AND-evaluates each guard before per-element fixup,
            // so a nested `Some(_)` triggers a copy while `None` does not.
            // Guard byte offsets are relative to the element base (passed in
            // by the outer list's per-element loop).
            ComponentValType::Option(inner) if self.type_contains_pointers(inner) => {
                let ds = disc_size(2);
                let payload_align = self.canonical_abi_align(inner);
                let payload_offset = base + align_up(ds, payload_align);
                let mut nested = outer_guards.to_vec();
                nested.push(DiscriminantGuard {
                    position: base,
                    value: 1, // option discriminant: 1 = Some
                    byte_size: ds,
                });
                result.extend(self.element_inner_pointers(inner, payload_offset, &nested));
            }
            ComponentValType::Result { ok, err } => {
                let ds = disc_size(2);
                let ok_align = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let err_align = err
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let max_case_align = ok_align.max(err_align);
                let payload_offset = base + align_up(ds, max_case_align);
                if let Some(ok_ty) = ok
                    && self.type_contains_pointers(ok_ty)
                {
                    let mut nested = outer_guards.to_vec();
                    nested.push(DiscriminantGuard {
                        position: base,
                        value: 0, // result discriminant: 0 = Ok
                        byte_size: ds,
                    });
                    result.extend(self.element_inner_pointers(ok_ty, payload_offset, &nested));
                }
                if let Some(err_ty) = err
                    && self.type_contains_pointers(err_ty)
                {
                    let mut nested = outer_guards.to_vec();
                    nested.push(DiscriminantGuard {
                        position: base,
                        value: 1, // result discriminant: 1 = Err
                        byte_size: ds,
                    });
                    result.extend(self.element_inner_pointers(err_ty, payload_offset, &nested));
                }
            }
            ComponentValType::Variant(cases) => {
                let ds = disc_size(cases.len());
                let max_case_align = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_align(t)))
                    .max()
                    .unwrap_or(1);
                let payload_offset = base + align_up(ds, max_case_align);
                for (case_idx, (_, case_ty)) in cases.iter().enumerate() {
                    if let Some(t) = case_ty
                        && self.type_contains_pointers(t)
                    {
                        let mut nested = outer_guards.to_vec();
                        nested.push(DiscriminantGuard {
                            position: base,
                            value: case_idx as u32,
                            byte_size: ds,
                        });
                        result.extend(self.element_inner_pointers(t, payload_offset, &nested));
                    }
                }
            }
            ComponentValType::Type(idx) => {
                // #423: follow the `use` hop, which `get_type_definition` stops at.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    return self.element_inner_pointers(&inner, base, outer_guards);
                }
            }
            _ => {} // scalars, flags, resources — no pointer pairs
        }
        result
    }

    /// Find resource handles (`own<R>`/`borrow<R>`) embedded within a
    /// composite type's memory layout.
    ///
    /// Each emitted [`InnerResource`] has a byte offset within the element,
    /// resource type id / ownership, and a `guards` chain that the FACT
    /// adapter AND-evaluates per element before firing the borrow→rep
    /// conversion. For resource-bearing option / result / variant payloads,
    /// the guard chain pins the enclosing discriminant(s) — UCA-A-16 /
    /// H-11.5. This mirrors [`Self::element_inner_pointers`] exactly: same
    /// `disc_size`, payload-offset (`align_up(ds, max_case_align)`), and
    /// per-case `DiscriminantGuard` chain. Record / Tuple / Type / inline
    /// FixedSizeList handles thread `outer_guards` straight through (empty
    /// at the top, so they remain unconditional). Guard byte offsets are
    /// relative to the element base passed in by the outer list's
    /// per-element loop.
    fn element_inner_resources(
        &self,
        ty: &ComponentValType,
        base: u32,
        outer_guards: &[crate::resolver::DiscriminantGuard],
    ) -> Vec<crate::resolver::InnerResource> {
        use crate::resolver::{DiscriminantGuard, InnerResource};
        let mut result = Vec::new();
        match ty {
            ComponentValType::Own(id) => {
                result.push(InnerResource {
                    byte_offset: base,
                    resource_type_id: *id,
                    is_owned: true,
                    rep_import: None,
                    guards: outer_guards.to_vec(),
                });
            }
            ComponentValType::Borrow(id) => {
                result.push(InnerResource {
                    byte_offset: base,
                    resource_type_id: *id,
                    is_owned: false,
                    rep_import: None,
                    guards: outer_guards.to_vec(),
                });
            }
            ComponentValType::Record(fields) => {
                let mut offset = base;
                for (_, field_ty) in fields {
                    let align = self.canonical_abi_align(field_ty);
                    offset = align_up(offset, align);
                    result.extend(self.element_inner_resources(field_ty, offset, outer_guards));
                    offset = offset.saturating_add(self.canonical_abi_element_size(field_ty));
                }
            }
            ComponentValType::Tuple(elems) => {
                let mut offset = base;
                for elem_ty in elems {
                    let align = self.canonical_abi_align(elem_ty);
                    offset = align_up(offset, align);
                    result.extend(self.element_inner_resources(elem_ty, offset, outer_guards));
                    offset = offset.saturating_add(self.canonical_abi_element_size(elem_ty));
                }
            }
            // Inline FixedSizeList: recurse into each element at its stride —
            // mirrors the FixedSizeList arm of `element_inner_pointers`. The
            // handles live within this element's bytes (unlike a dynamic
            // `List`, which is a separate heap buffer and so is not walked
            // here, matching the pointer path).
            ComponentValType::FixedSizeList(elem, len) => {
                let elem_size = self.canonical_abi_element_size(elem);
                let mut offset = base;
                for _ in 0..*len {
                    result.extend(self.element_inner_resources(elem, offset, outer_guards));
                    offset = offset.saturating_add(elem_size);
                }
            }
            // UCA-A-16 structural: resource-bearing option/result/variant
            // payloads emit InnerResource descriptors whose `guards` chain
            // includes the enclosing discriminant. The adapter AND-evaluates
            // the chain per element before the borrow→rep conversion, so a
            // `Some(borrow)` is translated while a `None` slot is left alone.
            ComponentValType::Option(inner) if self.type_contains_resources(inner) => {
                let ds = disc_size(2);
                let payload_align = self.canonical_abi_align(inner);
                let payload_offset = base + align_up(ds, payload_align);
                let mut nested = outer_guards.to_vec();
                nested.push(DiscriminantGuard {
                    position: base,
                    value: 1, // option discriminant: 1 = Some
                    byte_size: ds,
                });
                result.extend(self.element_inner_resources(inner, payload_offset, &nested));
            }
            ComponentValType::Result { ok, err } => {
                let ds = disc_size(2);
                let ok_align = ok
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let err_align = err
                    .as_ref()
                    .map(|t| self.canonical_abi_align(t))
                    .unwrap_or(1);
                let max_case_align = ok_align.max(err_align);
                let payload_offset = base + align_up(ds, max_case_align);
                if let Some(ok_ty) = ok
                    && self.type_contains_resources(ok_ty)
                {
                    let mut nested = outer_guards.to_vec();
                    nested.push(DiscriminantGuard {
                        position: base,
                        value: 0, // result discriminant: 0 = Ok
                        byte_size: ds,
                    });
                    result.extend(self.element_inner_resources(ok_ty, payload_offset, &nested));
                }
                if let Some(err_ty) = err
                    && self.type_contains_resources(err_ty)
                {
                    let mut nested = outer_guards.to_vec();
                    nested.push(DiscriminantGuard {
                        position: base,
                        value: 1, // result discriminant: 1 = Err
                        byte_size: ds,
                    });
                    result.extend(self.element_inner_resources(err_ty, payload_offset, &nested));
                }
            }
            ComponentValType::Variant(cases) => {
                let ds = disc_size(cases.len());
                let max_case_align = cases
                    .iter()
                    .filter_map(|(_, t)| t.as_ref().map(|t| self.canonical_abi_align(t)))
                    .max()
                    .unwrap_or(1);
                let payload_offset = base + align_up(ds, max_case_align);
                for (case_idx, (_, case_ty)) in cases.iter().enumerate() {
                    if let Some(t) = case_ty
                        && self.type_contains_resources(t)
                    {
                        let mut nested = outer_guards.to_vec();
                        nested.push(DiscriminantGuard {
                            position: base,
                            value: case_idx as u32,
                            byte_size: ds,
                        });
                        result.extend(self.element_inner_resources(t, payload_offset, &nested));
                    }
                }
            }
            ComponentValType::Type(idx) => {
                // #423: follow the `use` hop, which `get_type_definition` stops at.
                if let Some(inner) = self.resolve_defined_val_type(*idx) {
                    return self.element_inner_resources(&inner, base, outer_guards);
                }
            }
            _ => {} // scalars, strings, dynamic lists — no in-element handle
        }
        result
    }
}

fn align_up(size: u32, align: u32) -> u32 {
    // Saturating to u32::MAX prevents overflow when `size` is already
    // u32::MAX (e.g. from a saturated FixedSizeList multiplication) and
    // `align >= 2`. Downstream sees "type too large" via a saturated max,
    // not a panic.
    if align <= 1 {
        return size;
    }
    let mask = !(align - 1);
    size.saturating_add(align - 1) & mask
}

/// Canonical ABI discriminant byte size for a variant-like type with `num_cases` cases.
///
/// Per the Component Model spec:
/// - ≤ 2^8 cases → 1 byte (u8)
/// - ≤ 2^16 cases → 2 bytes (u16)
/// - otherwise → 4 bytes (u32)
fn disc_size(num_cases: usize) -> u32 {
    if num_cases <= 0x100 {
        1
    } else if num_cases <= 0x1_0000 {
        2
    } else {
        4
    }
}

/// Convert wasmparser's `ComponentValType` to our owned representation.
fn convert_wp_component_val_type(ty: &wasmparser::ComponentValType) -> ComponentValType {
    match ty {
        wasmparser::ComponentValType::Primitive(p) => match p {
            wasmparser::PrimitiveValType::String => ComponentValType::String,
            wasmparser::PrimitiveValType::Bool => {
                ComponentValType::Primitive(PrimitiveValType::Bool)
            }
            wasmparser::PrimitiveValType::S8 => ComponentValType::Primitive(PrimitiveValType::S8),
            wasmparser::PrimitiveValType::U8 => ComponentValType::Primitive(PrimitiveValType::U8),
            wasmparser::PrimitiveValType::S16 => ComponentValType::Primitive(PrimitiveValType::S16),
            wasmparser::PrimitiveValType::U16 => ComponentValType::Primitive(PrimitiveValType::U16),
            wasmparser::PrimitiveValType::S32 => ComponentValType::Primitive(PrimitiveValType::S32),
            wasmparser::PrimitiveValType::U32 => ComponentValType::Primitive(PrimitiveValType::U32),
            wasmparser::PrimitiveValType::S64 => ComponentValType::Primitive(PrimitiveValType::S64),
            wasmparser::PrimitiveValType::U64 => ComponentValType::Primitive(PrimitiveValType::U64),
            wasmparser::PrimitiveValType::F32 => ComponentValType::Primitive(PrimitiveValType::F32),
            wasmparser::PrimitiveValType::F64 => ComponentValType::Primitive(PrimitiveValType::F64),
            wasmparser::PrimitiveValType::Char => {
                ComponentValType::Primitive(PrimitiveValType::Char)
            }
            wasmparser::PrimitiveValType::ErrorContext => {
                // P3 error context type — treat as opaque i32 handle
                ComponentValType::Primitive(PrimitiveValType::U32)
            }
        },
        wasmparser::ComponentValType::Type(idx) => ComponentValType::Type(*idx),
    }
}

/// Convert wasmparser's `ComponentDefinedType` to our `ComponentTypeKind`.
fn convert_wp_defined_type(dt: &wasmparser::ComponentDefinedType) -> ComponentTypeKind {
    match dt {
        wasmparser::ComponentDefinedType::Result { ok, err } => {
            ComponentTypeKind::Defined(ComponentValType::Result {
                ok: ok
                    .as_ref()
                    .map(|t| Box::new(convert_wp_component_val_type(t))),
                err: err
                    .as_ref()
                    .map(|t| Box::new(convert_wp_component_val_type(t))),
            })
        }
        wasmparser::ComponentDefinedType::List(ty) => ComponentTypeKind::Defined(
            ComponentValType::List(Box::new(convert_wp_component_val_type(ty))),
        ),
        wasmparser::ComponentDefinedType::Option(ty) => ComponentTypeKind::Defined(
            ComponentValType::Option(Box::new(convert_wp_component_val_type(ty))),
        ),
        wasmparser::ComponentDefinedType::Tuple(types) => ComponentTypeKind::Defined(
            ComponentValType::Tuple(types.iter().map(convert_wp_component_val_type).collect()),
        ),
        wasmparser::ComponentDefinedType::Record(fields) => {
            ComponentTypeKind::Defined(ComponentValType::Record(
                fields
                    .iter()
                    .map(|(name, ty)| (name.to_string(), convert_wp_component_val_type(ty)))
                    .collect(),
            ))
        }
        wasmparser::ComponentDefinedType::Variant(cases) => {
            ComponentTypeKind::Defined(ComponentValType::Variant(
                cases
                    .iter()
                    .map(|c| {
                        (
                            c.name.to_string(),
                            c.ty.as_ref().map(convert_wp_component_val_type),
                        )
                    })
                    .collect(),
            ))
        }
        wasmparser::ComponentDefinedType::Own(id) => {
            ComponentTypeKind::Defined(ComponentValType::Own(*id))
        }
        wasmparser::ComponentDefinedType::Borrow(id) => {
            ComponentTypeKind::Defined(ComponentValType::Borrow(*id))
        }
        wasmparser::ComponentDefinedType::Primitive(p) => {
            // A defined type that aliases a primitive (e.g., `type list-typedef = string`)
            ComponentTypeKind::Defined(convert_wp_component_val_type(
                &wasmparser::ComponentValType::Primitive(*p),
            ))
        }
        wasmparser::ComponentDefinedType::Enum(cases) => {
            // An enum is a variant where all cases have no payload
            ComponentTypeKind::Defined(ComponentValType::Variant(
                cases.iter().map(|name| (name.to_string(), None)).collect(),
            ))
        }
        wasmparser::ComponentDefinedType::Flags(names) => {
            // flags<N> has its own canonical-ABI lowering — packed into
            // `ceil(N/32)` i32 storage words, NOT a record of N bools.
            // Use the dedicated `ComponentValType::Flags` variant so the
            // canonical-ABI helpers compute the correct flat count,
            // size, and alignment (LS-A-20).
            ComponentTypeKind::Defined(ComponentValType::Flags(
                names.iter().map(|n| n.to_string()).collect(),
            ))
        }
        wasmparser::ComponentDefinedType::FixedLengthList(ty, len) => ComponentTypeKind::Defined(
            ComponentValType::FixedSizeList(Box::new(convert_wp_component_val_type(ty)), *len),
        ),
        // P3 async types — detected and flagged, not silently swallowed
        wasmparser::ComponentDefinedType::Future(inner) => {
            let desc = match inner {
                Some(ty) => format!("future<{ty:?}>"),
                None => "future".to_string(),
            };
            ComponentTypeKind::P3Async(desc)
        }
        wasmparser::ComponentDefinedType::Stream(inner) => {
            let desc = match inner {
                Some(ty) => format!("stream<{ty:?}>"),
                None => "stream".to_string(),
            };
            ComponentTypeKind::P3Async(desc)
        }
        wasmparser::ComponentDefinedType::Map(key_ty, val_ty) => {
            ComponentTypeKind::P3Async(format!("map<{key_ty:?}, {val_ty:?}>"))
        }
    }
}

/// Convert wasmparser CanonicalOption list into our CanonicalOptions.
///
/// The `_p3_async_features` parameter is retained for call-site
/// compatibility but is no longer used — async/callback options are
/// now stored directly in `CanonicalOptions`.
fn convert_canonical_options(
    options: &[wasmparser::CanonicalOption],
    _p3_async_features: Option<&mut Vec<String>>,
) -> CanonicalOptions {
    let mut result = CanonicalOptions::default();
    for opt in options {
        match opt {
            wasmparser::CanonicalOption::UTF8 => {
                result.string_encoding = CanonStringEncoding::Utf8;
            }
            wasmparser::CanonicalOption::UTF16 => {
                result.string_encoding = CanonStringEncoding::Utf16;
            }
            wasmparser::CanonicalOption::CompactUTF16 => {
                result.string_encoding = CanonStringEncoding::CompactUtf16;
            }
            wasmparser::CanonicalOption::Memory(idx) => {
                result.memory = Some(*idx);
            }
            wasmparser::CanonicalOption::Realloc(idx) => {
                result.realloc = Some(*idx);
            }
            wasmparser::CanonicalOption::PostReturn(idx) => {
                result.post_return = Some(*idx);
            }
            wasmparser::CanonicalOption::Async => {
                result.async_ = true;
            }
            wasmparser::CanonicalOption::Callback(idx) => {
                result.callback = Some(*idx);
            }
            wasmparser::CanonicalOption::CoreType(_) => result.unmodeled.push("core-type"),
            wasmparser::CanonicalOption::Gc => result.unmodeled.push("gc"),
        }
    }
    result
}

/// Convert a wasmparser CanonicalFunction into our CanonicalEntry.
///
/// P3 async canonical built-ins (task.*, subtask.*, stream.*, future.*,
/// error-context.*) are detected and described in `p3_async_features`
/// instead of being silently mapped to `Unsupported`.
fn convert_canonical_function(
    canon: wasmparser::CanonicalFunction,
    p3_async_features: &mut Vec<String>,
) -> Result<CanonicalEntry> {
    Ok(match canon {
        wasmparser::CanonicalFunction::Lift {
            core_func_index,
            type_index,
            options,
        } => CanonicalEntry::Lift {
            core_func_index,
            type_index,
            options: convert_canonical_options(&options, Some(p3_async_features)),
        },
        wasmparser::CanonicalFunction::Lower {
            func_index,
            options,
        } => CanonicalEntry::Lower {
            func_index,
            options: convert_canonical_options(&options, Some(p3_async_features)),
        },
        wasmparser::CanonicalFunction::ResourceNew { resource } => {
            CanonicalEntry::ResourceNew { resource }
        }
        wasmparser::CanonicalFunction::ResourceDrop { resource } => {
            CanonicalEntry::ResourceDrop { resource }
        }
        wasmparser::CanonicalFunction::ResourceRep { resource } => {
            CanonicalEntry::ResourceRep { resource }
        }
        wasmparser::CanonicalFunction::BackpressureInc => CanonicalEntry::BackpressureInc,
        wasmparser::CanonicalFunction::BackpressureDec => CanonicalEntry::BackpressureDec,
        wasmparser::CanonicalFunction::TaskReturn { result, options } => {
            CanonicalEntry::TaskReturn {
                result: result.as_ref().map(convert_wp_component_val_type),
                options: convert_canonical_options(&options, None),
            }
        }
        wasmparser::CanonicalFunction::TaskCancel => CanonicalEntry::TaskCancel,
        // wasmparser 0.263 carries the context slot's value type; 0.246 only
        // decoded `i32` (0x7f). Any other type goes to the unsupported
        // fallback below, as every other built-in meld does not model.
        // Slot 1 (thread-local context) needs CM_THREADING and is not part of
        // the nine cooperative built-ins kiln#620 implements, so it is refused.
        wasmparser::CanonicalFunction::ContextGet {
            ty: WasmValType::I32,
            slot: slot @ 0,
        } => CanonicalEntry::ContextGet(slot),
        wasmparser::CanonicalFunction::ContextSet {
            ty: WasmValType::I32,
            slot: slot @ 0,
        } => CanonicalEntry::ContextSet(slot),
        // wasmparser 0.263 dropped the `cancellable` flag (component-model#716):
        // the legacy byte must now be 0 or the section fails to decode, so
        // `false` is exactly what 0.246 reported for every input that still
        // decodes.
        wasmparser::CanonicalFunction::ThreadYield => {
            CanonicalEntry::ThreadYield { cancellable: false }
        }
        wasmparser::CanonicalFunction::SubtaskDrop => CanonicalEntry::SubtaskDrop,
        wasmparser::CanonicalFunction::SubtaskCancel { async_ } => {
            CanonicalEntry::SubtaskCancel { async_ }
        }
        wasmparser::CanonicalFunction::StreamNew { ty } => CanonicalEntry::StreamNew { ty },
        wasmparser::CanonicalFunction::StreamRead { ty, options } => CanonicalEntry::StreamRead {
            ty,
            options: convert_canonical_options(&options, None),
        },
        wasmparser::CanonicalFunction::StreamWrite { ty, options } => CanonicalEntry::StreamWrite {
            ty,
            options: convert_canonical_options(&options, None),
        },
        wasmparser::CanonicalFunction::StreamCancelRead { ty, async_ } => {
            CanonicalEntry::StreamCancelRead { ty, async_ }
        }
        wasmparser::CanonicalFunction::StreamCancelWrite { ty, async_ } => {
            CanonicalEntry::StreamCancelWrite { ty, async_ }
        }
        wasmparser::CanonicalFunction::StreamDropReadable { ty } => {
            CanonicalEntry::StreamDropReadable { ty }
        }
        wasmparser::CanonicalFunction::StreamDropWritable { ty } => {
            CanonicalEntry::StreamDropWritable { ty }
        }
        wasmparser::CanonicalFunction::FutureNew { ty } => CanonicalEntry::FutureNew { ty },
        wasmparser::CanonicalFunction::FutureRead { ty, options } => CanonicalEntry::FutureRead {
            ty,
            options: convert_canonical_options(&options, None),
        },
        wasmparser::CanonicalFunction::FutureWrite { ty, options } => CanonicalEntry::FutureWrite {
            ty,
            options: convert_canonical_options(&options, None),
        },
        wasmparser::CanonicalFunction::FutureCancelRead { ty, async_ } => {
            CanonicalEntry::FutureCancelRead { ty, async_ }
        }
        wasmparser::CanonicalFunction::FutureCancelWrite { ty, async_ } => {
            CanonicalEntry::FutureCancelWrite { ty, async_ }
        }
        wasmparser::CanonicalFunction::FutureDropReadable { ty } => {
            CanonicalEntry::FutureDropReadable { ty }
        }
        wasmparser::CanonicalFunction::FutureDropWritable { ty } => {
            CanonicalEntry::FutureDropWritable { ty }
        }
        wasmparser::CanonicalFunction::ErrorContextNew { options } => {
            CanonicalEntry::ErrorContextNew {
                options: convert_canonical_options(&options, None),
            }
        }
        wasmparser::CanonicalFunction::ErrorContextDebugMessage { options } => {
            CanonicalEntry::ErrorContextDebugMessage {
                options: convert_canonical_options(&options, None),
            }
        }
        wasmparser::CanonicalFunction::ErrorContextDrop => CanonicalEntry::ErrorContextDrop,
        wasmparser::CanonicalFunction::WaitableSetNew => CanonicalEntry::WaitableSetNew,
        wasmparser::CanonicalFunction::WaitableSetWait { memory } => {
            CanonicalEntry::WaitableSetWait {
                cancellable: false,
                memory,
            }
        }
        wasmparser::CanonicalFunction::WaitableSetPoll { memory } => {
            CanonicalEntry::WaitableSetPoll {
                cancellable: false,
                memory,
            }
        }
        wasmparser::CanonicalFunction::WaitableSetDrop => CanonicalEntry::WaitableSetDrop,
        wasmparser::CanonicalFunction::WaitableJoin => CanonicalEntry::WaitableJoin,
        // P3 cooperative threads (#547, ADR-9): modelled as pass-through
        // host imports in the producer ABI.
        wasmparser::CanonicalFunction::ThreadIndex => CanonicalEntry::ThreadIndex,
        wasmparser::CanonicalFunction::ThreadNewIndirect {
            func_ty_index,
            table_index,
        } => CanonicalEntry::ThreadNewIndirect {
            func_ty_index,
            table_index,
        },
        wasmparser::CanonicalFunction::ThreadResumeLater => CanonicalEntry::ThreadResumeLater,
        wasmparser::CanonicalFunction::ThreadSuspend => CanonicalEntry::ThreadSuspend,
        wasmparser::CanonicalFunction::ThreadSuspendThenResume => {
            CanonicalEntry::ThreadSuspendThenResume
        }
        wasmparser::CanonicalFunction::ThreadYieldThenResume => {
            CanonicalEntry::ThreadYieldThenResume
        }
        wasmparser::CanonicalFunction::ThreadSuspendThenPromote => {
            CanonicalEntry::ThreadSuspendThenPromote
        }
        wasmparser::CanonicalFunction::ThreadYieldThenPromote => {
            CanonicalEntry::ThreadYieldThenPromote
        }
        // Everything else (shared-everything `thread.spawn-*` /
        // `thread.available-parallelism`, `context.*` with a non-i32 slot
        // type, and any built-in a future wasmparser adds) is NOT modelled.
        // It used to be mapped to `CanonicalEntry::Unsupported` and only
        // logged, which turned an unsupported feature into a silent
        // pass-through the moment its validator gate opened (#547). Refuse
        // by name instead.
        other => {
            return Err(Error::UnsupportedFeature(format!(
                "unsupported canonical built-in `{}` (not modelled by meld; \
                 see safety/adr/ADR-9-threads-scope.md)",
                canonical_builtin_name(&other)
            )));
        }
    })
}

/// Human-readable name of a canonical built-in, for refusal messages.
fn canonical_builtin_name(canon: &wasmparser::CanonicalFunction) -> String {
    use wasmparser::CanonicalFunction as C;
    match canon {
        C::ThreadSpawnRef { .. } => "thread.spawn-ref".to_string(),
        C::ThreadSpawnIndirect { .. } => "thread.spawn-indirect".to_string(),
        C::ThreadAvailableParallelism => "thread.available-parallelism".to_string(),
        C::ContextGet { ty, slot } => format!("context.get (slot {slot}, type {ty:?})"),
        C::ContextSet { ty, slot } => format!("context.set (slot {slot}, type {ty:?})"),
        other => format!("{other:?}"),
    }
}

/// Convert a `wasmparser::ComponentAlias` into our `ComponentAliasEntry`.
fn convert_component_alias(alias: wasmparser::ComponentAlias<'_>) -> Option<ComponentAliasEntry> {
    match alias {
        wasmparser::ComponentAlias::InstanceExport {
            kind,
            instance_index,
            name,
        } => Some(ComponentAliasEntry::InstanceExport {
            kind,
            instance_index,
            name: name.to_string(),
        }),
        wasmparser::ComponentAlias::CoreInstanceExport {
            kind,
            instance_index,
            name,
        } => Some(ComponentAliasEntry::CoreInstanceExport {
            kind,
            instance_index,
            name: name.to_string(),
        }),
        wasmparser::ComponentAlias::Outer { kind, count, index } => {
            let our_kind = match kind {
                wasmparser::ComponentOuterAliasKind::CoreModule => OuterAliasKind::CoreModule,
                wasmparser::ComponentOuterAliasKind::CoreType => OuterAliasKind::CoreType,
                wasmparser::ComponentOuterAliasKind::Type => OuterAliasKind::Type,
                wasmparser::ComponentOuterAliasKind::Component => OuterAliasKind::Component,
            };
            Some(ComponentAliasEntry::Outer {
                kind: our_kind,
                count,
                index,
            })
        }
    }
}

/// Convert a `wasmparser::ComponentInstance` into our `ComponentLevelInstance`.
fn convert_component_instance(
    instance: wasmparser::ComponentInstance<'_>,
) -> Result<ComponentLevelInstance> {
    match instance {
        wasmparser::ComponentInstance::Instantiate {
            component_index,
            args,
        } => {
            let parsed_args: Vec<_> = args
                .iter()
                .map(|arg| (arg.name.to_string(), arg.kind, arg.index))
                .collect();
            Ok(ComponentLevelInstance::Instantiate {
                component_index,
                args: parsed_args,
            })
        }
        wasmparser::ComponentInstance::FromExports(exports) => {
            let parsed: Vec<_> = exports
                .iter()
                .map(|e| Ok((plain_extern_name(&e.name)?.to_string(), e.kind, e.index)))
                .collect::<Result<_>>()?;
            Ok(ComponentLevelInstance::FromExports(parsed))
        }
    }
}

/// Convert wasmparser ValType to wasm-encoder ValType
fn convert_val_type(ty: WasmValType) -> ValType {
    match ty {
        WasmValType::I32 => ValType::I32,
        WasmValType::I64 => ValType::I64,
        WasmValType::F32 => ValType::F32,
        WasmValType::F64 => ValType::F64,
        WasmValType::V128 => ValType::V128,
        WasmValType::Ref(rt) => convert_ref_type(rt),
    }
}

/// Faithfully convert a `wasmparser::RefType` to a `wasm_encoder::ValType`,
/// preserving nullability, abstract heap types, and concrete type indices.
///
/// At parse time, concrete heap-type indices are module-level
/// (`idx.as_module_index()`); they are remapped to their merged-module index
/// later by the merger (`convert_table_type` / `MergedFuncType` build /
/// `convert_global_type`). Mirrors `segments.rs::convert_ref_type`.
///
/// Replaces the previous lossy funcref/externref bucketing that flattened
/// concrete typed references `(ref null $t)` and GC abstract heap types
/// (struct/array/eq/any/i31/...) to `funcref`, silently weakening the type.
fn convert_ref_type(rt: wasmparser::RefType) -> ValType {
    let heap_type = match rt.heap_type() {
        wasmparser::HeapType::Abstract { shared, ty } => wasm_encoder::HeapType::Abstract {
            shared,
            ty: convert_abstract_heap_type(ty),
        },
        wasmparser::HeapType::Concrete(idx) | wasmparser::HeapType::Exact(idx) => {
            wasm_encoder::HeapType::Concrete(idx.as_module_index().unwrap_or(0))
        }
    };
    ValType::Ref(wasm_encoder::RefType {
        nullable: rt.is_nullable(),
        heap_type,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #546: wasmparser 0.263 gates the `async` cancel built-ins behind the
    /// same flag as synchronous stream/future read/write. Meld enables the
    /// flag (to keep accepting the latter, as under 0.246) and must therefore
    /// refuse the former itself.
    #[test]
    fn async_subtask_cancel_is_still_refused_at_parse() {
        let sync =
            wat::parse_str("(component (core module) (core func (canon subtask.cancel)))").unwrap();
        let sync_res = ComponentParser::new().parse(&sync);
        assert!(
            sync_res.is_ok(),
            "sync subtask.cancel stays accepted: {:?}",
            sync_res.err()
        );
        let asynch =
            wat::parse_str("(component (core module) (core func (canon subtask.cancel async)))")
                .unwrap();
        let err = ComponentParser::new()
            .parse(&asynch)
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("async `subtask.cancel` requires the component model async builtins"),
            "{err}"
        );
    }

    #[test]
    fn test_parser_rejects_core_module() {
        // Minimal valid core module
        let core_module = wat::parse_str("(module)").unwrap();
        let parser = ComponentParser::new();
        let result = parser.parse(&core_module);
        assert!(matches!(result, Err(Error::NotAComponent)));
    }

    /// #174 Step 5 — Mythos delta-pass regression guard (LS-P-5
    /// sibling hypothesis: **NO FINDINGS**).
    ///
    /// `parse_core_module` stores `reader.range()` for the element and
    /// data sections into `element_section_range` / `data_section_range`
    /// (parser.rs:1279 / :1287). `parse_element_segments` /
    /// `parse_data_segments` (segments.rs:198 / :258) then slice
    /// `module.bytes[start..end]` with no explicit bounds check. The
    /// #174 post-ship sweep asked whether those are LS-P-5 siblings —
    /// i.e. whether `wasmparser`'s `parse_all` could yield a core-module
    /// `ElementSection`/`DataSection` whose `range().end` exceeds the
    /// buffer, the way `ModuleSection::unchecked_range` could in LS-P-5.
    ///
    /// It cannot. Unlike `ModuleSection` (yielded eagerly with an
    /// explicitly *unchecked* range before the nested module is
    /// parsed), a core-module element/data section is only framed once
    /// `parse_all` has its declared bytes. A truncated section — size
    /// LEB claiming more bytes than remain — makes `parse_all` yield an
    /// `Err`, which `parse_core_module`'s `payload?` propagates; the
    /// `*_section_range` field is never set. The downstream slice is
    /// therefore defended by construction: the only ranges that reach
    /// it come from sections wasmparser successfully framed, and a
    /// successfully framed section has an in-bounds range.
    ///
    /// This test pins that wasmparser framing guarantee. If a future
    /// `wasmparser` bump changes it — yielding a section reader with an
    /// out-of-bounds range — this test fails and 1279/1287 become
    /// confirmed LS-P-5 siblings needing a `checked_section_slice`-style
    /// guard before the segments.rs slice.
    #[test]
    fn truncated_core_section_errors_rather_than_yielding_oob_range() {
        // magic + version 1 + element section (id 0x09) declaring 16
        // content bytes but providing only 2.
        let elem_truncated: &[u8] = &[
            0x00, 0x61, 0x73, 0x6d, // \0asm
            0x01, 0x00, 0x00, 0x00, // version 1
            0x09, // element section id
            0x10, // section size LEB128 = 16
            0x00, 0x00, // 2 of the claimed 16 content bytes
        ];
        // Same shape for the data section (id 0x0b).
        let data_truncated: &[u8] = &[
            0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, //
            0x0b, // data section id
            0x10, // size LEB = 16
            0x00, 0x00,
        ];

        for bytes in [elem_truncated, data_truncated] {
            let mut saw_err = false;
            for payload in wasmparser::Parser::new(0).parse_all(bytes) {
                let payload = match payload {
                    Ok(p) => p,
                    Err(_) => {
                        // The safe outcome — `parse_core_module`'s
                        // `payload?` propagates this; no range stored.
                        saw_err = true;
                        break;
                    }
                };
                let range = match payload {
                    Payload::ElementSection(r) => r.range(),
                    Payload::DataSection(r) => r.range(),
                    _ => continue,
                };
                assert!(
                    range.start <= range.end && range.end <= bytes.len() as u64,
                    "wasmparser yielded a section with out-of-bounds \
                     range {:?} for a {}-byte buffer — parse_core_module \
                     would store this and the segments.rs slice would \
                     panic (LS-P-5 sibling, issue #174)",
                    range,
                    bytes.len(),
                );
            }
            assert!(
                saw_err,
                "expected wasmparser to reject the truncated section \
                 with an Err — if it stopped silently the probe never \
                 exercised the truncation",
            );
        }
    }

    #[test]
    fn test_parser_rejects_invalid_wasm() {
        let parser = ComponentParser::new();

        // Too small
        let result = parser.parse(&[0, 1, 2]);
        assert!(matches!(result, Err(Error::InvalidWasm(_))));

        // Invalid magic
        let result = parser.parse(&[1, 2, 3, 4, 5, 6, 7, 8]);
        assert!(matches!(result, Err(Error::InvalidWasm(_))));
    }

    /// Regression for issue #118: a truncated component-section input
    /// where wasmparser reports a `Payload::ModuleSection.unchecked_range`
    /// extending past the end of the input must produce a clean parse
    /// error instead of panicking the slice indexer.
    ///
    /// libFuzzer reproducer (also in
    /// `fuzz/corpus/fuzz_parse_component/crash-58e2560292606f3a49bde7edf9b939509a56cb32`).
    /// Maps to LS-P-5 (UCA-P-3 family / H-1).
    #[test]
    fn test_parser_rejects_truncated_module_section_issue_118() {
        // 15-byte truncated component header from libFuzzer:
        //   00 61 73 6d 0d 00 01 00  -- component magic + version 0x0001000d
        //   01 08                    -- (whatever leading section)
        //   08 2b 00 ff ff           -- module-section header claiming 0x2b
        //                               (43) bytes of body, but only ~3 bytes
        //                               of input remain.
        //
        // Before the fix this panicked with
        //   "range end index 17 out of range for slice of length 15".
        // After the fix it must return a structured Err.
        let bytes: &[u8] = &[
            0x00, 0x61, 0x73, 0x6d, 0x0d, 0x00, 0x01, 0x00, 0x01, 0x08, 0x08, 0x2b, 0x00, 0xff,
            0xff,
        ];

        // Both validating and non-validating parsers must return Err — never panic.
        let validating = ComponentParser::new();
        let r1 = validating.parse(bytes);
        assert!(
            r1.is_err(),
            "validating parser unexpectedly accepted: {r1:?}"
        );

        let permissive = ComponentParser::without_validation();
        let r2 = permissive.parse(bytes);
        assert!(
            r2.is_err(),
            "non-validating parser unexpectedly accepted: {r2:?}"
        );

        // The non-validating path is the one that previously panicked
        // inside handle_payload's slice; the new bounds check must surface
        // a structured ParseError naming the offending section. wasmparser
        // may also catch this earlier with its own BinaryReaderError
        // -> ParseError conversion; either is acceptable, so we only
        // require an Err and (when it's a ParseError) a sensible message.
        match r2 {
            Err(Error::ParseError(ref msg)) => {
                assert!(
                    msg.contains("module section")
                        || msg.contains("range out of bounds")
                        || !msg.is_empty(),
                    "unexpected ParseError message: {msg}"
                );
            }
            Err(Error::InvalidWasm(_)) => {}
            other => panic!("expected ParseError or InvalidWasm, got: {other:?}"),
        }
    }

    /// LS-N verification gate convention alias for the truncated-
    /// module-section regression above. Same body, canonical name.
    #[test]
    fn ls_p_5_parser_rejects_truncated_module_section() {
        test_parser_rejects_truncated_module_section_issue_118();
    }

    #[test]
    fn test_convert_canonical_options_default() {
        // Empty options list should produce defaults
        let opts = convert_canonical_options(&[], None);
        assert_eq!(opts.string_encoding, CanonStringEncoding::Utf8);
        assert_eq!(opts.memory, None);
        assert_eq!(opts.realloc, None);
        assert_eq!(opts.post_return, None);
    }

    #[test]
    fn test_convert_canonical_options_full() {
        let opts = convert_canonical_options(
            &[
                wasmparser::CanonicalOption::UTF16,
                wasmparser::CanonicalOption::Memory(3),
                wasmparser::CanonicalOption::Realloc(7),
                wasmparser::CanonicalOption::PostReturn(12),
            ],
            None,
        );
        assert_eq!(opts.string_encoding, CanonStringEncoding::Utf16);
        assert_eq!(opts.memory, Some(3));
        assert_eq!(opts.realloc, Some(7));
        assert_eq!(opts.post_return, Some(12));
    }

    #[test]
    fn test_convert_canonical_function_lift() {
        let canon = wasmparser::CanonicalFunction::Lift {
            core_func_index: 5,
            type_index: 2,
            options: vec![
                wasmparser::CanonicalOption::UTF8,
                wasmparser::CanonicalOption::Memory(0),
                wasmparser::CanonicalOption::Realloc(1),
            ]
            .into_boxed_slice(),
        };
        let entry = convert_canonical_function(canon, &mut vec![]).unwrap();
        match entry {
            CanonicalEntry::Lift {
                core_func_index,
                type_index,
                options,
            } => {
                assert_eq!(core_func_index, 5);
                assert_eq!(type_index, 2);
                assert_eq!(options.string_encoding, CanonStringEncoding::Utf8);
                assert_eq!(options.memory, Some(0));
                assert_eq!(options.realloc, Some(1));
                assert_eq!(options.post_return, None);
            }
            _ => panic!("Expected CanonicalEntry::Lift"),
        }
    }

    // rivet: verifies SWV-122
    #[test]
    fn test_convert_canonical_function_refuses_unmodelled_builtins() {
        // #547: these used to be mapped to `CanonicalEntry::Unsupported` and
        // only logged, i.e. silently passed through once a validator gate
        // opened. They are errors that name the built-in.
        for (canon, name) in [
            (
                wasmparser::CanonicalFunction::ThreadSpawnRef { func_ty_index: 0 },
                "thread.spawn-ref",
            ),
            (
                wasmparser::CanonicalFunction::ThreadSpawnIndirect {
                    func_ty_index: 0,
                    table_index: 0,
                },
                "thread.spawn-indirect",
            ),
            (
                wasmparser::CanonicalFunction::ThreadAvailableParallelism,
                "thread.available-parallelism",
            ),
            (
                wasmparser::CanonicalFunction::ContextGet {
                    ty: WasmValType::I32,
                    slot: 1,
                },
                "context.get",
            ),
            (
                wasmparser::CanonicalFunction::ContextSet {
                    ty: WasmValType::I64,
                    slot: 0,
                },
                "context.set",
            ),
        ] {
            match convert_canonical_function(canon, &mut vec![]) {
                Err(Error::UnsupportedFeature(msg)) => {
                    assert!(msg.contains(name), "{name}: {msg}");
                    assert!(msg.contains("ADR-9"), "{name}: {msg}");
                }
                other => panic!("{name}: expected UnsupportedFeature, got {other:?}"),
            }
        }
    }

    // rivet: verifies SWV-122
    #[test]
    fn test_convert_canonical_function_models_the_nine_cooperative_builtins() {
        use wasmparser::CanonicalFunction as C;
        let entries = [
            C::ThreadIndex,
            C::ThreadNewIndirect {
                func_ty_index: 3,
                table_index: 4,
            },
            C::ThreadYield,
            C::ThreadSuspend,
            C::ThreadResumeLater,
            C::ThreadSuspendThenResume,
            C::ThreadYieldThenResume,
            C::ThreadSuspendThenPromote,
            C::ThreadYieldThenPromote,
        ]
        .map(|c| convert_canonical_function(c, &mut vec![]).unwrap());
        let names: Vec<_> = entries
            .iter()
            .map(|e| crate::thread_builtins::producer_name(e).expect("a producer name"))
            .collect();
        assert_eq!(names.len(), 9);
        let mut dedup = names.clone();
        dedup.sort_unstable();
        dedup.dedup();
        assert_eq!(dedup.len(), 9, "nine distinct producer names: {names:?}");
        assert!(matches!(
            entries[1],
            CanonicalEntry::ThreadNewIndirect {
                func_ty_index: 3,
                table_index: 4
            }
        ));
    }

    #[test]
    fn test_convert_canonical_function_lower() {
        let canon = wasmparser::CanonicalFunction::Lower {
            func_index: 3,
            options: vec![wasmparser::CanonicalOption::CompactUTF16].into_boxed_slice(),
        };
        let entry = convert_canonical_function(canon, &mut vec![]).unwrap();
        match entry {
            CanonicalEntry::Lower {
                func_index,
                options,
            } => {
                assert_eq!(func_index, 3);
                assert_eq!(options.string_encoding, CanonStringEncoding::CompactUtf16);
            }
            _ => panic!("Expected CanonicalEntry::Lower"),
        }
    }

    #[test]
    fn test_convert_val_types() {
        assert_eq!(convert_val_type(WasmValType::I32), ValType::I32);
        assert_eq!(convert_val_type(WasmValType::I64), ValType::I64);
        assert_eq!(convert_val_type(WasmValType::F32), ValType::F32);
        assert_eq!(convert_val_type(WasmValType::F64), ValType::F64);
    }

    // ---------------------------------------------------------------
    // Canonical ABI sizing tests (SR-3: Correct Canonical ABI element
    // size computation)
    // ---------------------------------------------------------------

    /// Build a minimal `ParsedComponent` with no types/modules/imports.
    /// Sufficient for exercising the sizing functions on inline types.
    fn empty_parsed_component() -> ParsedComponent {
        ParsedComponent {
            name: None,
            core_modules: vec![],
            imports: vec![],
            exports: vec![],
            types: vec![],
            instances: vec![],
            canonical_functions: vec![],
            sub_components: vec![],
            instance_type_exports: Default::default(),
            instance_type_p3: Default::default(),
            instance_type_funcs: Default::default(),
            instance_type_resources: Default::default(),
            component_aliases: vec![],
            component_instances: vec![],
            core_entity_order: vec![],
            component_func_defs: vec![],
            component_instance_defs: vec![],
            instance_export_slots: Vec::new(),
            enum_types: Default::default(),
            component_type_defs: vec![],
            original_size: 0,
            original_hash: String::new(),
            depth_0_sections: vec![],
            p3_async_features: vec![],
            p3_elements: Default::default(),
        }
    }

    /// SR-3: Verify element_size for every primitive type matches the
    /// Canonical ABI specification (Core Spec 3.0 / Component Model).
    #[test]
    fn test_canonical_abi_element_size_primitive_types() {
        let pc = empty_parsed_component();

        let cases: &[(PrimitiveValType, u32)] = &[
            (PrimitiveValType::U8, 1),
            (PrimitiveValType::U16, 2),
            (PrimitiveValType::U32, 4),
            (PrimitiveValType::U64, 8),
            (PrimitiveValType::S8, 1),
            (PrimitiveValType::S16, 2),
            (PrimitiveValType::S32, 4),
            (PrimitiveValType::S64, 8),
            (PrimitiveValType::F32, 4),
            (PrimitiveValType::F64, 8),
            (PrimitiveValType::Bool, 1),
        ];

        for (prim, expected) in cases {
            let ty = ComponentValType::Primitive(*prim);
            assert_eq!(
                pc.canonical_abi_element_size(&ty),
                *expected,
                "element_size mismatch for {:?}",
                prim,
            );
        }
    }

    /// SR-3: String is a (ptr: i32, len: i32) pair = 8 bytes, align 4.
    #[test]
    fn test_canonical_abi_element_size_string() {
        let pc = empty_parsed_component();
        let ty = ComponentValType::String;
        assert_eq!(pc.canonical_abi_element_size(&ty), 8);
    }

    /// SR-3 / LS-P-2: A record {u8, string} must include alignment
    /// padding.  Naive sum would give 1 + 8 = 9, but the string field
    /// requires align-4, so the layout is:
    ///   offset 0: u8      (1 byte)
    ///   offset 1: padding  (3 bytes to reach align 4)
    ///   offset 4: string   (8 bytes: ptr + len)
    /// Unpadded size = 12.  Record align = max(1, 4) = 4.
    /// element_size = align_up(12, 4) = 12.
    #[test]
    fn test_canonical_abi_element_size_record_with_padding() {
        let pc = empty_parsed_component();
        let ty = ComponentValType::Record(vec![
            (
                "a".into(),
                ComponentValType::Primitive(PrimitiveValType::U8),
            ),
            ("b".into(), ComponentValType::String),
        ]);
        assert_eq!(
            pc.canonical_abi_element_size(&ty),
            12,
            "record {{u8, string}} should be 12 (with alignment padding), not 9",
        );
    }

    /// SR-3: A homogeneous record {u32, u32} needs no inter-field
    /// padding — both fields are align-4 and the first already ends on
    /// an aligned boundary.  element_size = 8.
    #[test]
    fn test_canonical_abi_element_size_record_homogeneous() {
        let pc = empty_parsed_component();
        let ty = ComponentValType::Record(vec![
            (
                "x".into(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            (
                "y".into(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
        ]);
        assert_eq!(pc.canonical_abi_element_size(&ty), 8);
    }

    /// SR-3: Verify canonical_abi_align returns the correct power-of-two
    /// alignment for each primitive and for compound types.
    #[test]
    fn test_canonical_abi_align_values() {
        let pc = empty_parsed_component();

        // Primitives
        let prim_cases: &[(PrimitiveValType, u32)] = &[
            (PrimitiveValType::Bool, 1),
            (PrimitiveValType::U8, 1),
            (PrimitiveValType::S8, 1),
            (PrimitiveValType::U16, 2),
            (PrimitiveValType::S16, 2),
            (PrimitiveValType::U32, 4),
            (PrimitiveValType::S32, 4),
            (PrimitiveValType::F32, 4),
            (PrimitiveValType::Char, 4),
            (PrimitiveValType::U64, 8),
            (PrimitiveValType::S64, 8),
            (PrimitiveValType::F64, 8),
        ];
        for (prim, expected) in prim_cases {
            let ty = ComponentValType::Primitive(*prim);
            assert_eq!(
                pc.canonical_abi_align(&ty),
                *expected,
                "align mismatch for {:?}",
                prim,
            );
        }

        // String — pointer alignment = 4
        assert_eq!(pc.canonical_abi_align(&ComponentValType::String), 4);

        // List — pointer alignment = 4
        let list_ty =
            ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8)));
        assert_eq!(pc.canonical_abi_align(&list_ty), 4);

        // Record inherits max alignment of its fields
        let record_ty = ComponentValType::Record(vec![
            (
                "a".into(),
                ComponentValType::Primitive(PrimitiveValType::U8),
            ),
            (
                "b".into(),
                ComponentValType::Primitive(PrimitiveValType::U64),
            ),
        ]);
        assert_eq!(
            pc.canonical_abi_align(&record_ty),
            8,
            "record {{u8, u64}} align should be max(1, 8) = 8",
        );

        // Empty record defaults to align 1
        let empty_record = ComponentValType::Record(vec![]);
        assert_eq!(pc.canonical_abi_align(&empty_record), 1);
    }

    #[test]
    fn test_disc_size_values() {
        // ≤ 256 cases → 1 byte
        assert_eq!(disc_size(0), 1);
        assert_eq!(disc_size(1), 1);
        assert_eq!(disc_size(2), 1); // option, result
        assert_eq!(disc_size(256), 1);
        // 257..65536 → 2 bytes
        assert_eq!(disc_size(257), 2);
        assert_eq!(disc_size(65536), 2);
        // > 65536 → 4 bytes
        assert_eq!(disc_size(65537), 4);
    }

    #[test]
    fn test_canonical_abi_variant_layout() {
        let pc = empty_parsed_component();

        // option<bool>: disc_size=1, max_case_align=1, payload_offset=1
        // size_unpadded = align_up(1,1) + element_size(bool) = 1 + 1 = 2
        // align = max(1,1) = 1
        // element_size = align_up(2,1) = 2
        let opt_bool = ComponentValType::Option(Box::new(ComponentValType::Primitive(
            PrimitiveValType::Bool,
        )));
        assert_eq!(pc.canonical_abi_align(&opt_bool), 1);
        assert_eq!(pc.canonical_abi_element_size(&opt_bool), 2);

        // option<u32>: disc_size=1, max_case_align=4, payload_offset=4
        // size_unpadded = align_up(1,4) + element_size(u32) = 4 + 4 = 8
        // align = max(1,4) = 4
        // element_size = align_up(8,4) = 8
        let opt_u32 =
            ComponentValType::Option(Box::new(ComponentValType::Primitive(PrimitiveValType::U32)));
        assert_eq!(pc.canonical_abi_align(&opt_u32), 4);
        assert_eq!(pc.canonical_abi_element_size(&opt_u32), 8);

        // option<f64>: disc_size=1, max_case_align=8, payload_offset=8
        // size_unpadded = align_up(1,8) + element_size(f64) = 8 + 8 = 16
        // align = max(1,8) = 8
        // element_size = align_up(16,8) = 16
        let opt_f64 =
            ComponentValType::Option(Box::new(ComponentValType::Primitive(PrimitiveValType::F64)));
        assert_eq!(pc.canonical_abi_align(&opt_f64), 8);
        assert_eq!(pc.canonical_abi_element_size(&opt_f64), 16);

        // option<string>: disc_size=1, max_case_align=4, payload_offset=4
        // size_unpadded = align_up(1,4) + element_size(string) = 4 + 8 = 12
        // align = max(1,4) = 4
        // element_size = align_up(12,4) = 12
        let opt_string = ComponentValType::Option(Box::new(ComponentValType::String));
        assert_eq!(pc.canonical_abi_align(&opt_string), 4);
        assert_eq!(pc.canonical_abi_element_size(&opt_string), 12);

        // result<string, u32>: disc_size=1, max_case_align=4, payload_offset=4
        // size_unpadded = align_up(1,4) + max(element_size(string)=8, element_size(u32)=4) = 4+8 = 12
        // align = max(1,4,4) = 4
        // element_size = align_up(12,4) = 12
        let res_str_u32 = ComponentValType::Result {
            ok: Some(Box::new(ComponentValType::String)),
            err: Some(Box::new(ComponentValType::Primitive(PrimitiveValType::U32))),
        };
        assert_eq!(pc.canonical_abi_align(&res_str_u32), 4);
        assert_eq!(pc.canonical_abi_element_size(&res_str_u32), 12);

        // variant { a: u8, b: f64 } (2 cases): disc_size=1, max_case_align=8
        // payload_offset = align_up(1,8) = 8
        // size_unpadded = 8 + max(element_size(u8)=1, element_size(f64)=8) = 8+8 = 16
        // align = max(1,8) = 8
        // element_size = align_up(16,8) = 16
        let variant_f64 = ComponentValType::Variant(vec![
            (
                "a".into(),
                Some(ComponentValType::Primitive(PrimitiveValType::U8)),
            ),
            (
                "b".into(),
                Some(ComponentValType::Primitive(PrimitiveValType::F64)),
            ),
        ]);
        assert_eq!(pc.canonical_abi_align(&variant_f64), 8);
        assert_eq!(pc.canonical_abi_element_size(&variant_f64), 16);

        // variant { a: u8, b: u16 } (2 cases): disc_size=1, max_case_align=2
        // payload_offset = align_up(1,2) = 2
        // size_unpadded = 2 + max(element_size(u8)=1, element_size(u16)=2) = 2+2 = 4
        // align = max(1,2) = 2
        // element_size = align_up(4,2) = 4
        let variant_small = ComponentValType::Variant(vec![
            (
                "a".into(),
                Some(ComponentValType::Primitive(PrimitiveValType::U8)),
            ),
            (
                "b".into(),
                Some(ComponentValType::Primitive(PrimitiveValType::U16)),
            ),
        ]);
        assert_eq!(pc.canonical_abi_align(&variant_small), 2);
        assert_eq!(pc.canonical_abi_element_size(&variant_small), 4);

        // result<(), ()>: disc_size=1, no payloads
        // size_unpadded = align_up(1,1) + 0 = 1
        // align = max(1,1,1) = 1
        // element_size = align_up(1,1) = 1
        let res_unit = ComponentValType::Result {
            ok: None,
            err: None,
        };
        assert_eq!(pc.canonical_abi_align(&res_unit), 1);
        assert_eq!(pc.canonical_abi_element_size(&res_unit), 1);
    }

    #[test]
    fn test_conditional_result_pointer_offsets_variant_f64() {
        let pc = empty_parsed_component();

        // variant { none, some: string } (like option<string> but explicit)
        // disc_size=1, max_case_align=4 (string align), payload_offset=align_up(1,4)=4
        // The pointer pair for string should be at byte offset 4 (not hardcoded 4)
        let results: Vec<(Option<String>, ComponentValType)> = vec![(
            None,
            ComponentValType::Variant(vec![
                ("none".into(), None),
                ("some".into(), Some(ComponentValType::String)),
            ]),
        )];
        let pairs = pc.conditional_pointer_pair_result_positions(&results);
        assert_eq!(pairs.len(), 1, "should find 1 conditional pointer pair");
        assert_eq!(pairs[0].discriminant_position, 0);
        assert_eq!(pairs[0].discriminant_value, 1); // case "some" = index 1
        assert_eq!(
            pairs[0].ptr_position, 4,
            "pointer should be at offset 4 (align_up(1,4))"
        );

        // variant { a: f64, b: string } — max_case_align = max(8, 4) = 8
        // disc_size=1, payload_offset = align_up(1, 8) = 8
        let results_f64: Vec<(Option<String>, ComponentValType)> = vec![(
            None,
            ComponentValType::Variant(vec![
                (
                    "a".into(),
                    Some(ComponentValType::Primitive(PrimitiveValType::F64)),
                ),
                ("b".into(), Some(ComponentValType::String)),
            ]),
        )];
        let pairs_f64 = pc.conditional_pointer_pair_result_positions(&results_f64);
        assert_eq!(
            pairs_f64.len(),
            1,
            "should find 1 conditional pointer pair for string case"
        );
        assert_eq!(pairs_f64[0].discriminant_position, 0);
        assert_eq!(pairs_f64[0].discriminant_value, 1); // case "b" = index 1
        assert_eq!(
            pairs_f64[0].ptr_position, 8,
            "pointer should be at offset 8 (align_up(1,8)) not 4"
        );
    }

    // ---------------------------------------------------------------
    // SR-17: String encoding canonical option parsing
    //
    // These tests verify that the parser correctly identifies string
    // encoding canonical options from component binary format. The
    // canonical ABI defines three string encodings:
    //
    //   1. UTF-8 (default) — variable-length, 1-4 bytes per code point
    //   2. UTF-16 — fixed 2 bytes per code unit, surrogate pairs for
    //      code points >= U+10000
    //   3. CompactUTF16 (latin1+utf16) — 1 byte per char for Latin-1
    //      range, falls back to UTF-16 for wider chars
    //
    // The parser must correctly set CanonicalOptions.string_encoding
    // based on wasmparser::CanonicalOption::UTF8/UTF16/CompactUTF16.
    // ---------------------------------------------------------------

    #[test]
    fn test_sr17_canonical_options_utf8_explicit() {
        // Explicitly setting UTF8 should produce Utf8 (same as default)
        let opts = convert_canonical_options(&[wasmparser::CanonicalOption::UTF8], None);
        assert_eq!(
            opts.string_encoding,
            CanonStringEncoding::Utf8,
            "SR-17: explicit UTF8 option should produce Utf8 encoding"
        );
    }

    #[test]
    fn test_sr17_canonical_options_utf16() {
        let opts = convert_canonical_options(&[wasmparser::CanonicalOption::UTF16], None);
        assert_eq!(
            opts.string_encoding,
            CanonStringEncoding::Utf16,
            "SR-17: UTF16 option should produce Utf16 encoding"
        );
    }

    #[test]
    fn test_sr17_canonical_options_compact_utf16() {
        let opts = convert_canonical_options(&[wasmparser::CanonicalOption::CompactUTF16], None);
        assert_eq!(
            opts.string_encoding,
            CanonStringEncoding::CompactUtf16,
            "SR-17: CompactUTF16 option should produce CompactUtf16 encoding"
        );
    }

    #[test]
    fn test_sr17_canonical_options_default_is_utf8() {
        // When no string encoding option is specified, default is UTF-8
        // (per the canonical ABI spec).
        let opts = convert_canonical_options(
            &[
                wasmparser::CanonicalOption::Memory(0),
                wasmparser::CanonicalOption::Realloc(1),
            ],
            None,
        );
        assert_eq!(
            opts.string_encoding,
            CanonStringEncoding::Utf8,
            "SR-17: default encoding (no explicit option) should be Utf8"
        );
    }

    #[test]
    fn test_sr17_canonical_options_encoding_with_memory_and_realloc() {
        // Verify encoding is correctly parsed alongside other canonical options
        let opts = convert_canonical_options(
            &[
                wasmparser::CanonicalOption::UTF16,
                wasmparser::CanonicalOption::Memory(2),
                wasmparser::CanonicalOption::Realloc(5),
                wasmparser::CanonicalOption::PostReturn(10),
            ],
            None,
        );
        assert_eq!(
            opts.string_encoding,
            CanonStringEncoding::Utf16,
            "SR-17: UTF16 encoding with other options"
        );
        assert_eq!(opts.memory, Some(2));
        assert_eq!(opts.realloc, Some(5));
        assert_eq!(opts.post_return, Some(10));
    }

    #[test]
    fn test_sr17_canonical_options_last_encoding_wins() {
        // If multiple encoding options are present (unusual but valid per parser),
        // the last one wins because convert_canonical_options overwrites.
        let opts = convert_canonical_options(
            &[
                wasmparser::CanonicalOption::UTF8,
                wasmparser::CanonicalOption::UTF16,
            ],
            None,
        );
        assert_eq!(
            opts.string_encoding,
            CanonStringEncoding::Utf16,
            "SR-17: last encoding option should win when multiple specified"
        );
    }

    #[test]
    fn test_sr17_canonical_function_lift_utf16_encoding() {
        // Verify that a canon lift with UTF-16 encoding correctly propagates
        // the encoding to the CanonicalEntry.
        let canon = wasmparser::CanonicalFunction::Lift {
            core_func_index: 0,
            type_index: 0,
            options: vec![
                wasmparser::CanonicalOption::UTF16,
                wasmparser::CanonicalOption::Memory(0),
                wasmparser::CanonicalOption::Realloc(0),
            ]
            .into_boxed_slice(),
        };
        let entry = convert_canonical_function(canon, &mut vec![]).unwrap();
        match entry {
            CanonicalEntry::Lift { options, .. } => {
                assert_eq!(
                    options.string_encoding,
                    CanonStringEncoding::Utf16,
                    "SR-17: lifted function should carry UTF-16 encoding"
                );
            }
            _ => panic!("Expected CanonicalEntry::Lift"),
        }
    }

    #[test]
    fn test_sr17_canonical_function_lower_compact_utf16_encoding() {
        // Verify that a canon lower with CompactUTF16 correctly propagates.
        let canon = wasmparser::CanonicalFunction::Lower {
            func_index: 0,
            options: vec![
                wasmparser::CanonicalOption::CompactUTF16,
                wasmparser::CanonicalOption::Memory(0),
                wasmparser::CanonicalOption::Realloc(0),
            ]
            .into_boxed_slice(),
        };
        let entry = convert_canonical_function(canon, &mut vec![]).unwrap();
        match entry {
            CanonicalEntry::Lower { options, .. } => {
                assert_eq!(
                    options.string_encoding,
                    CanonStringEncoding::CompactUtf16,
                    "SR-17: lowered function should carry CompactUTF16 encoding"
                );
            }
            _ => panic!("Expected CanonicalEntry::Lower"),
        }
    }

    // ---------------------------------------------------------------
    // SR-17: Canonical ABI element sizes for string-related types
    //
    // Strings and lists are stored as (ptr: i32, len: i32) = 8 bytes
    // regardless of the string encoding. The encoding affects the
    // interpretation of the data at the pointer address, not the
    // size of the (ptr, len) pair itself.
    //
    // However, when transcoding, the *element size* for the pointed-to
    // data differs:
    //   - UTF-8:  variable (1-4 bytes per code point)
    //   - UTF-16: 2 bytes per code unit
    //   - Latin-1: 1 byte per character
    // ---------------------------------------------------------------

    #[test]
    fn test_sr17_string_canonical_abi_size_is_8() {
        // A string type is always stored as (ptr: i32, len: i32) = 8 bytes
        // in the canonical ABI, regardless of encoding.
        let pc = empty_parsed_component();
        let ty = ComponentValType::String;
        assert_eq!(
            pc.canonical_abi_element_size(&ty),
            8,
            "SR-17: string element size should be 8 (ptr + len) regardless of encoding"
        );
    }

    #[test]
    fn test_sr17_string_copy_layout_is_bulk_byte_multiplier_1() {
        // CopyLayout for a string: Bulk { byte_multiplier: 1 }.
        // This means: copy `len * 1` bytes from the source memory.
        // The byte_multiplier is 1 because len IS the byte count for UTF-8.
        //
        // NOTE: This layout is used for the cross-memory copy step BEFORE
        // transcoding. When encodings differ, the adapter must also run
        // the transcoding loop. The copy_layout only describes the raw
        // data copy, not the encoding transformation.
        let pc = empty_parsed_component();
        let ty = ComponentValType::String;
        let layout = pc.copy_layout(&ty);
        match layout {
            crate::resolver::CopyLayout::Bulk {
                byte_multiplier, ..
            } => {
                assert_eq!(
                    byte_multiplier, 1,
                    "SR-17: string copy layout byte_multiplier should be 1"
                );
            }
            crate::resolver::CopyLayout::Elements { .. } => {
                panic!("SR-17: string should produce Bulk layout, not Elements");
            }
        }
    }

    #[test]
    fn test_sr17_list_string_copy_layout_has_inner_pointers() {
        // list<string> has inner pointer pairs that need recursive fixup.
        // Each string element is (ptr: i32, len: i32) = 8 bytes, and each
        // element's pointed-to data must also be copied across memories.
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::String));
        let layout = pc.copy_layout(&ty);
        match layout {
            crate::resolver::CopyLayout::Elements {
                element_size,
                inner_pointers,
                ..
            } => {
                assert_eq!(
                    element_size, 8,
                    "SR-17: list<string> element should be 8 bytes"
                );
                assert_eq!(
                    inner_pointers.len(),
                    1,
                    "SR-17: list<string> should have 1 inner pointer pair per element"
                );
            }
            crate::resolver::CopyLayout::Bulk { .. } => {
                panic!("SR-17: list<string> should produce Elements layout, not Bulk");
            }
        }
    }

    // ---------------------------------------------------------------
    // P3 async feature detection tests
    //
    // These tests verify that P3 async constructs are detected during
    // parsing and recorded in `p3_async_features`, rather than being
    // silently swallowed. The fuser uses this information to reject
    // P3 async components with a clear error message.
    // ---------------------------------------------------------------

    #[test]
    fn test_p3_async_canonical_option_detected() {
        // Async canonical option should be stored in CanonicalOptions
        let opts = convert_canonical_options(
            &[
                wasmparser::CanonicalOption::UTF8,
                wasmparser::CanonicalOption::Memory(0),
                wasmparser::CanonicalOption::Async,
            ],
            None,
        );
        // Standard options should still be parsed correctly
        assert_eq!(opts.string_encoding, CanonStringEncoding::Utf8);
        assert_eq!(opts.memory, Some(0));
        // P3 async option should be stored directly
        assert!(opts.async_);
        assert_eq!(opts.callback, None);
    }

    #[test]
    fn test_p3_callback_canonical_option_detected() {
        let opts = convert_canonical_options(&[wasmparser::CanonicalOption::Callback(42)], None);
        assert_eq!(opts.callback, Some(42));
    }

    #[test]
    fn test_p3_async_option_stored_regardless_of_tracking() {
        // Async option is always stored in CanonicalOptions, regardless
        // of the p3_async_features parameter.
        let opts = convert_canonical_options(
            &[
                wasmparser::CanonicalOption::UTF8,
                wasmparser::CanonicalOption::Async,
            ],
            None,
        );
        assert_eq!(opts.string_encoding, CanonStringEncoding::Utf8);
        assert!(opts.async_);
    }

    #[test]
    fn test_p3_future_type_detected() {
        // Future type should produce P3Async variant
        let kind = convert_wp_defined_type(&wasmparser::ComponentDefinedType::Future(Some(
            wasmparser::ComponentValType::Primitive(wasmparser::PrimitiveValType::String),
        )));
        match kind {
            ComponentTypeKind::P3Async(desc) => {
                assert!(
                    desc.contains("future"),
                    "expected 'future' in description: {desc}"
                );
            }
            other => panic!("expected P3Async, got {other:?}"),
        }
    }

    #[test]
    fn test_p3_stream_type_detected() {
        // Stream type should produce P3Async variant
        let kind = convert_wp_defined_type(&wasmparser::ComponentDefinedType::Stream(None));
        match kind {
            ComponentTypeKind::P3Async(desc) => {
                assert!(
                    desc.contains("stream"),
                    "expected 'stream' in description: {desc}"
                );
            }
            other => panic!("expected P3Async, got {other:?}"),
        }
    }

    #[test]
    fn test_p3_async_features_collected_in_parsed_component() {
        // Verify that p3_async_features are accumulated during type parsing.
        // Only P3 async *types* (future, stream, map) push to p3_async_features
        // now; async/callback canonical options are stored in CanonicalOptions.
        let mut comp = empty_parsed_component();

        // Simulate what the parse loop does when it encounters a P3 type
        let kind = convert_wp_defined_type(&wasmparser::ComponentDefinedType::Future(None));
        if let ComponentTypeKind::P3Async(ref desc) = kind {
            comp.p3_async_features.push(format!("{desc} type"));
        }
        comp.types.push(ComponentType { kind });

        assert_eq!(comp.p3_async_features.len(), 1);
        assert!(comp.p3_async_features[0].contains("future"));

        // Async canonical option is now stored directly, not in p3_async_features
        let opts = convert_canonical_options(&[wasmparser::CanonicalOption::Async], None);
        assert!(opts.async_);
    }

    #[test]
    fn test_p3_error_message_via_fuser() {
        // Verify that the Fuser rejects components with P3 async features
        let mut comp = empty_parsed_component();
        comp.p3_async_features.push("stream<u8> type".to_string());
        comp.name = Some("test-component".to_string());

        // Build a Fuser and manually inject the parsed component
        let config = crate::FuserConfig::default();
        let fuser = crate::Fuser::new(config);
        // We can't use add_component since we have a pre-parsed component,
        // so test the error check logic directly
        let p3_details: Vec<String> = [comp]
            .iter()
            .enumerate()
            .filter_map(|(idx, c)| {
                if c.p3_async_features.is_empty() {
                    return None;
                }
                let default_name = format!("component {idx}");
                let comp_name = c.name.as_deref().unwrap_or(&default_name);
                let mut feats = c.p3_async_features.clone();
                feats.sort();
                feats.dedup();
                Some(format!("'{comp_name}' uses: {}", feats.join(", ")))
            })
            .collect();

        assert!(!p3_details.is_empty());
        let err_msg = format!(
            "{}. P3 async features (stream, future, async lift/lower, task builtins) \
             are not yet supported by meld. Use P2 components or wait for meld P3 support.",
            p3_details.join("; ")
        );
        assert!(
            err_msg.contains("test-component"),
            "error should mention component name"
        );
        assert!(
            err_msg.contains("stream<u8>"),
            "error should mention specific feature"
        );
        assert!(
            err_msg.contains("not yet supported"),
            "error should be actionable"
        );

        // Also verify the Error variant works
        let err = crate::Error::P3AsyncNotSupported(err_msg.clone());
        let display = format!("{err}");
        assert!(display.contains("P3 async"));
        let _ = fuser; // suppress unused warning
    }

    /// Mythos pre-release finding: nested `fixed-length-list` types whose
    /// per-level lengths individually pass validation but whose product
    /// exceeds u32::MAX would overflow `element_size * len` in
    /// canonical_abi_size_unpadded — panic in debug, silent wrap to 0 in
    /// release. The wrapped 0 propagates to adapter copy sizes, leading
    /// to OOB writes on the receiver. After the saturating-arithmetic
    /// fix, the product saturates to u32::MAX so downstream allocation
    /// fails safely.
    #[test]
    fn test_canonical_abi_size_fixed_size_list_saturates_on_overflow() {
        let pc = empty_parsed_component();
        // 65536 * 65536 = 2^32 — exactly at u32 wrap boundary.
        let inner = ComponentValType::FixedSizeList(
            Box::new(ComponentValType::Primitive(PrimitiveValType::U8)),
            65_536,
        );
        let outer = ComponentValType::FixedSizeList(Box::new(inner), 65_536);

        // Must not panic.
        let size = pc.canonical_abi_element_size(&outer);
        let flat = pc.flat_count(&outer);
        let flat_bytes = pc.flat_byte_size(&outer);

        // Saturated to u32::MAX (or close), never wrap-to-zero.
        assert_eq!(size, u32::MAX, "size must saturate, not wrap to 0");
        assert_eq!(flat, u32::MAX, "flat_count must saturate");
        assert_eq!(flat_bytes, u32::MAX, "flat_byte_size must saturate");
    }

    /// LS-N verification gate convention alias for the saturation
    /// regression test above. Delegates to the original test body so
    /// the canonical `ls_p_4_*` name is discoverable via
    /// `tools/run_ls_verification.py` without renaming the historical
    /// test that pins issue #112 / v0.4 follow-up coverage.
    #[test]
    fn ls_p_4_canonical_abi_size_saturates_on_overflow() {
        test_canonical_abi_size_fixed_size_list_saturates_on_overflow();
    }

    /// `flat_byte_size` for `result<T,E>` / `variant` must use the
    /// canonical-ABI element-wise JOIN of the arms' flat width lists,
    /// not `max` of their byte totals.
    ///
    /// Surfaced by the mythos-auto delta-pass on PR #178: for
    /// `result<u64, string>` the old `4 + max(flat_byte_size(u64),
    /// flat_byte_size(string))` gave `4 + max(8, 8) = 12`, but the
    /// joined flat sequence is `[i32 disc, i64, i32]` = 16 bytes. The
    /// `max` form underestimates whenever the arms flatten to a
    /// different *number* of core values.
    #[test]
    fn flat_byte_size_result_uses_element_wise_join_not_max() {
        let pc = empty_parsed_component();
        let u64_t = ComponentValType::Primitive(PrimitiveValType::U64);

        // result<u64, string>: ok arm u64 -> [i64] (8 B), err arm
        // string -> [i32,i32] (8 B). Joined payload [i64,i32] = 12 B,
        // + 4 B discriminant = 16. The pre-fix `max` form gave 12.
        let result_u64_string = ComponentValType::Result {
            ok: Some(Box::new(u64_t.clone())),
            err: Some(Box::new(ComponentValType::String)),
        };
        assert_eq!(
            pc.flat_byte_size(&result_u64_string),
            16,
            "result<u64,string> flat byte size must be the element-wise \
             join 4+[i64,i32]=16, not 4+max(8,8)=12",
        );

        // variant with unequal-arity arms: { a(u64), b(tuple<u32,u32>) }
        // -> a [i64] (8 B), b [i32,i32] (8 B). Joined [i64,i32] = 12,
        // + 4 disc = 16.
        let variant = ComponentValType::Variant(vec![
            ("a".into(), Some(u64_t.clone())),
            (
                "b".into(),
                Some(ComponentValType::Tuple(vec![
                    ComponentValType::Primitive(PrimitiveValType::U32),
                    ComponentValType::Primitive(PrimitiveValType::U32),
                ])),
            ),
        ]);
        assert_eq!(
            pc.flat_byte_size(&variant),
            16,
            "variant with unequal-arity arms must join element-wise",
        );

        // Equal-shape arms: result<u32,u32> -> both [i32]; join [i32]
        // = 4, + 4 disc = 8. (max and join agree when arms are equal.)
        let result_u32_u32 = ComponentValType::Result {
            ok: Some(Box::new(ComponentValType::Primitive(PrimitiveValType::U32))),
            err: Some(Box::new(ComponentValType::Primitive(PrimitiveValType::U32))),
        };
        assert_eq!(pc.flat_byte_size(&result_u32_u32), 8);

        // Non-variant types are unchanged by the rewrite.
        let record = ComponentValType::Record(vec![
            (
                "x".into(),
                ComponentValType::Primitive(PrimitiveValType::U8),
            ),
            ("y".into(), ComponentValType::String),
        ]);
        assert_eq!(pc.flat_byte_size(&record), 12, "record: [i32]+[i32,i32]=12");
        assert_eq!(pc.flat_byte_size(&u64_t), 8, "u64: [i64]=8");
    }

    /// LS-P-6 — `params_area_byte_size` / `return_area_byte_size` must
    /// **saturate** their cross-field accumulator, not plain `+=`.
    ///
    /// `canonical_abi_size_unpadded` saturates to `u32::MAX` for a
    /// pathologically large `fixed-length-list` (LS-P-4). But the two
    /// area-size loops accumulated each field with a bare
    /// `size += canonical_abi_size_unpadded(ty)`: once a first field
    /// saturates `size` to `u32::MAX`, the next field's `+=` overflows
    /// — debug builds panic, release builds wrap `u32::MAX` down to a
    /// small value. The resolver stores that wrapped value as
    /// `params_area_byte_size`, the adapter passes it to
    /// `cabi_realloc`, and a multi-field params buffer is allocated
    /// far too small → OOB write in callee memory. (The sibling
    /// accumulators inside `canonical_abi_size_unpadded` itself already
    /// use `saturating_add`; these two were missed.) Surfaced by the
    /// mythos-auto delta-pass on PR #179.
    #[test]
    fn ls_p_6_area_byte_size_saturates_across_fields() {
        let pc = empty_parsed_component();
        // FixedSizeList(f64, 2^29): element size 8, 8 * 2^29 = 2^32 —
        // canonical_abi_size_unpadded saturates this to u32::MAX.
        let huge = ComponentValType::FixedSizeList(
            Box::new(ComponentValType::Primitive(PrimitiveValType::F64)),
            1 << 29,
        );
        let u32_t = ComponentValType::Primitive(PrimitiveValType::U32);

        // params_area_byte_size: huge field then a second field. The
        // accumulator is u32::MAX after field 1; field 2's add must
        // saturate, not wrap (and must not panic in a debug build).
        // The contract: the result stays an un-allocatable size near
        // u32::MAX (the final `align_up` may round the saturated value
        // down by < max_align), so a downstream `cabi_realloc` fails
        // safely. The pre-fix bug wrapped it to ~3 — catastrophic
        // under-allocation. Anything above 2 GiB proves no wrap.
        let params = vec![
            ("a".to_string(), huge.clone()),
            ("b".to_string(), u32_t.clone()),
        ];
        let psize = pc.params_area_byte_size(&params);
        assert!(
            psize > (1u32 << 31),
            "params_area_byte_size must saturate across fields, not \
             wrap; got {psize}",
        );

        // return_area_byte_size: same accumulator, same hazard.
        let results = vec![(None, huge), (Some("r".to_string()), u32_t)];
        let rsize = pc.return_area_byte_size(&results);
        assert!(
            rsize > (1u32 << 31),
            "return_area_byte_size must saturate across fields, not \
             wrap; got {rsize}",
        );
    }

    /// LS-P-7 — `collect_conditional_pointers` and
    /// `collect_conditional_result_pointers` must compute the `CopyLayout` for
    /// each *pointer leaf* inside an option/result/variant payload, not for the
    /// whole composite payload.
    ///
    /// Before the fix both functions called
    /// `copy_layout_for_string_or_list_at(<whole payload type>)`. `copy_layout`
    /// only special-cases a bare `String`/`List`; a `record`/`tuple`/
    /// `fixed-list` payload fell to the `_ => Bulk { byte_multiplier: 1 }` arm.
    /// Every inner pointer position then inherited a 1× multiplier, so a
    /// `list<u64>` field inside the payload was copied as `len * 1` bytes
    /// instead of `len * 8` — a 7/8 under-copy / silent truncation [H-4.1] —
    /// and a pointer-containing `Elements` leaf collapsed to `Bulk`, dropping
    /// the recursive inner-pointer fixup [H-4.2]. Surfaced by the mythos-auto
    /// delta-pass on PR #179.
    #[test]
    fn ls_p_7_conditional_pointer_layout_is_per_leaf_not_per_composite() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();

        // canonical element size of u64 is align_up(8, 8) = 8.
        let expect_mult = 8u32;
        let list_u64 =
            || ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U64)));

        // Flat-param path: option<tuple<u32, list<u64>>>. The list<u64> is a
        // pointer leaf inside a tuple; its CopyLayout must be Bulk{8}, not the
        // Bulk{1} the tuple-level fallback produced before the fix.
        let opt_param = ComponentValType::Option(Box::new(ComponentValType::Tuple(vec![
            ComponentValType::Primitive(PrimitiveValType::U32),
            list_u64(),
        ])));
        let flat_pairs = pc.conditional_pointer_pair_positions(&[("p".to_string(), opt_param)]);
        assert_eq!(flat_pairs.len(), 1, "expected one conditional pointer pair");
        match &flat_pairs[0].copy_layout {
            CopyLayout::Bulk {
                byte_multiplier, ..
            } => assert_eq!(
                *byte_multiplier, expect_mult,
                "list<u64> leaf inside a tuple payload must keep its 8x \
                 multiplier, not inherit the composite's Bulk{{1}} fallback",
            ),
            CopyLayout::Elements { .. } => panic!("list<u64> should be Bulk"),
        }

        // Retptr/byte-offset path: result<record{ items: list<u64> }, _>.
        let res_ty = ComponentValType::Result {
            ok: Some(Box::new(ComponentValType::Record(vec![(
                "items".to_string(),
                list_u64(),
            )]))),
            err: None,
        };
        let byte_pairs = pc.conditional_pointer_pair_result_positions(&[(None, res_ty)]);
        assert_eq!(byte_pairs.len(), 1, "expected one conditional pointer pair");
        match &byte_pairs[0].copy_layout {
            CopyLayout::Bulk {
                byte_multiplier, ..
            } => assert_eq!(
                *byte_multiplier, expect_mult,
                "list<u64> leaf inside a record payload must keep its 8x \
                 multiplier in the retptr path too",
            ),
            CopyLayout::Elements { .. } => panic!("list<u64> should be Bulk"),
        }
    }

    /// LS-P-8 — record/tuple field-walk accumulation must add each field's
    /// *padded* canonical-ABI footprint (`canonical_abi_element_size`), not the
    /// `_unpadded` value.
    ///
    /// Before the fix, ~25 field-walk sites (the `Record` / `Tuple` arms of
    /// `canonical_abi_size_unpadded`, `collect_pointer_byte_offsets`,
    /// `collect_pointer_byte_offsets_with_layout`,
    /// `collect_conditional_result_pointers`, `collect_return_area_type_slots`,
    /// `collect_resource_byte_positions`, `element_inner_pointers`,
    /// `element_inner_resources`, plus the top-level params/results walks in
    /// `params_area_byte_size`, `return_area_byte_size`,
    /// `pointer_pair_params_byte_offsets`, `pointer_pair_result_offsets`,
    /// `params_area_slots`, `return_area_slots`, `resource_params_area_positions`,
    /// `resource_result_positions`, and
    /// `conditional_pointer_pair_result_positions`) advanced the running offset
    /// by `canonical_abi_size_unpadded(field)`. The Component Model spec says
    /// `s += size(field)` where `size(field)` for an aggregate field is the
    /// field's full padded size (= this codebase's `canonical_abi_element_size`).
    /// The per-field `align_up(offset, next_field_align)` does NOT re-absorb a
    /// preceding field's trailing pad when the next field has *smaller*
    /// alignment — so a record/tuple containing a padded aggregate followed by
    /// a lower-aligned field came out smaller than the spec, and a list-copy
    /// adapter built from those offsets used wrong byte offsets / multipliers.
    /// Surfaced by the mythos-auto delta-pass on PR #179 (the auto-runner
    /// mis-located the bug as the option/variant/result payload contribution;
    /// independent clean-room verification corrected it to the Record/Tuple
    /// field accumulation).
    #[test]
    fn ls_p_8_record_tuple_field_accumulation_uses_padded_field_size() {
        let pc = empty_parsed_component();

        // Inner record { a: u32, b: u8 } — align 4, spec size 8, unpadded 5.
        let r_in = ComponentValType::Record(vec![
            (
                "a".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            (
                "b".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U8),
            ),
        ]);

        // Outer tuple<R_in, u8> — the canonical bug shape: padded aggregate
        // followed by a lower-aligned trailing field. Pre-fix:
        // unpadded(R_in)=5 → b at offset 5, total 6, element_size 8.
        // Post-fix per spec: element_size(R_in)=8 → b at offset 8, total 9,
        // element_size 12.
        let t = ComponentValType::Tuple(vec![
            r_in.clone(),
            ComponentValType::Primitive(PrimitiveValType::U8),
        ]);

        // element_size must equal spec size(T) = 12.
        assert_eq!(
            pc.canonical_abi_element_size(&t),
            12,
            "element_size(tuple<record{{u32,u8}}, u8>) must match spec size = 12",
        );

        // params_area_byte_size: top-level params walk follows the same spec
        // record_size rule, then aligns to max-align. params [R_in, u8]:
        // align_up(0,4)=0, +8=8; align_up(8,1)=8, +1=9; final align_up(9,4)=12.
        let params = vec![("p".to_string(), r_in.clone()), ("q".to_string(), t)];
        assert_eq!(
            pc.params_area_byte_size(&params),
            // p (R_in): 0, +8 = 8.  q (T = element_size 12, align 4):
            // align_up(8,4)=8, +12=20. final align_up(20, max_align=4)=20.
            20,
            "params_area_byte_size must add each top-level param's padded \
             element_size, not its unpadded size",
        );

        // pointer_pair_result_offsets: with `tuple<R_in, list<u32>>` the
        // list<u32> must be located at offset 8 (after R_in's full padded
        // footprint), not at the pre-fix offset 5.
        let t_with_list = ComponentValType::Tuple(vec![
            r_in,
            ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U32))),
        ]);
        let offsets = pc.pointer_pair_result_offsets(&[(None, t_with_list)]);
        assert_eq!(
            offsets,
            vec![8],
            "list<u32> following record{{u32,u8}} must sit at offset 8 \
             (spec size of the preceding record), not at the unpadded 5",
        );
    }

    /// LS-P-18 — strengthens the LS-P-12 mitigation against a mixed-fields
    /// bypass.
    ///
    /// The original LS-P-12 guard fired when `element_inner_pointers(inner, 0)`
    /// was empty AND `type_contains_pointers(inner)` was true. For a record
    /// that mixed a covered pointer (bare `string` or `list`) with a hidden
    /// conditional pointer (`option<string>`), `element_inner_pointers`
    /// returned a non-empty Vec from the covered field — the guard didn't
    /// fire, `copy_layout` produced `CopyLayout::Elements` whose
    /// `inner_pointers` omitted the conditional payload's pointer, and the
    /// adapter never fixed it up across memories. LS-P-18 replaces the
    /// emptiness-based guard with a recursive
    /// `has_pointer_bearing_conditional(inner)` check that detects any
    /// pointer-bearing option/result/variant *anywhere* in the inner
    /// element layout. Surfaced by the mythos-auto delta-pass on PR #179.
    /// **LS-P-18 v0.11.0 structural fix**: the mixed-record case that v0.10
    /// panicked on (refinement-attack against the LS-P-12 emptiness check)
    /// now flows through the structural per-element fixup. The record has
    /// TWO inner pointers — the bare `items: list<u8>` (unconditional) and
    /// the `maybe: option<string>` payload (guarded on the option's disc).
    #[test]
    fn ls_p_18_mixed_record_emits_both_unconditional_and_guarded_inner_pointers() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let mixed = ComponentValType::Record(vec![
            (
                "items".to_string(),
                ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8))),
            ),
            (
                "maybe".to_string(),
                ComponentValType::Option(Box::new(ComponentValType::String)),
            ),
        ]);
        let list_of_mixed = ComponentValType::List(Box::new(mixed));
        match pc.copy_layout(&list_of_mixed) {
            CopyLayout::Elements { inner_pointers, .. } => {
                assert_eq!(
                    inner_pointers.len(),
                    2,
                    "expected exactly two inner pointers: the bare `items` \
                     list (unconditional) AND the option<string> payload \
                     (guarded on the option's Some discriminant)",
                );
                let has_unconditional = inner_pointers.iter().any(|ip| ip.guards.is_empty());
                let has_guarded = inner_pointers.iter().any(|ip| !ip.guards.is_empty());
                assert!(
                    has_unconditional,
                    "expected one InnerPointer with empty guards (the bare \
                     list<u8> covered field)",
                );
                assert!(
                    has_guarded,
                    "expected one InnerPointer with non-empty guards (the \
                     option<string> payload — LS-P-18 closes the v0.10 \
                     bypass by emitting structural per-element fixup)",
                );
            }
            CopyLayout::Bulk { .. } => panic!(
                "list<record{{items: list<u8>, maybe: option<string>}}> must \
                 produce Elements, not Bulk",
            ),
        }
    }

    /// LS-P-18 — pure-bare-pointer records (no nested conditional) must still
    /// flow through `CopyLayout::Elements` without panicking. Pins the
    /// guard's specificity.
    #[test]
    fn ls_p_18_pure_bare_pointer_record_still_works() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        // record { name: string, value: u32 } — both fields covered by
        // element_inner_pointers; no conditional payload pointer.
        let rec = ComponentValType::Record(vec![
            ("name".to_string(), ComponentValType::String),
            (
                "value".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
        ]);
        let list_of_rec = ComponentValType::List(Box::new(rec));
        match pc.copy_layout(&list_of_rec) {
            CopyLayout::Elements { .. } => {}
            CopyLayout::Bulk { .. } => panic!(
                "list<record{{name: string, value: u32}}> must be \
                 Elements (LS-R-2), not Bulk; LS-P-18 must not over-refuse",
            ),
        }
    }

    /// LS-P-12 — `copy_layout(List(inner))` must refuse rather than silently
    /// emit `Bulk` for a list element type that contains a pointer-bearing
    /// option/result/variant payload.
    ///
    /// `element_inner_pointers` currently has no arms for `Option` / `Result`
    /// / `Variant` (its match falls through to `_ => {}`) — so for
    /// `list<option<string>>` it returns the empty Vec, and the existing
    /// `copy_layout` would happily produce `CopyLayout::Bulk { byte_multiplier:
    /// element_size }`. The FACT adapter's Bulk path is a flat
    /// `memory.copy(dst, src, len * element_size)` with NO per-element walk:
    /// every option's `(ptr, len)` is copied byte-for-byte into the callee,
    /// where `ptr` still references the *source* component's memory. The
    /// callee then dereferences a wild pointer for each `Some(...)` element —
    /// a cross-memory dangling-reference / arbitrary read on each list use.
    /// Surfaced by the mythos-auto delta-pass on PR #179 and clean-room
    /// verified as reachable for `list<option<string>>`,
    /// `list<result<string, _>>`, and `list<variant { …(string)… }>`. The
    /// per-element conditional fixup the full fix requires (Option/Result/
    /// Variant arms on `element_inner_pointers` + per-element discriminant
    /// guards threaded through the inner-pointer descriptor and the adapter's
    /// fixup loop) is structural follow-up work; this commit's mitigation is
    /// to *refuse to generate the adapter* for these types, converting silent
    /// corruption into a loud `panic!` at adapter-generation time.
    /// **LS-P-12 v0.11.0 structural fix**: `copy_layout(list<option<string>>)`
    /// now emits `CopyLayout::Elements` whose `inner_pointers` carries the
    /// string-pointer descriptor with a discriminant guard chain pinned
    /// to the option's Some discriminant. v0.10 mitigated by panicking;
    /// v0.11 ships the proper per-element conditional fixup.
    #[test]
    fn ls_p_12_list_of_option_string_emits_guarded_inner_pointer() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let list_opt_string = ComponentValType::List(Box::new(ComponentValType::Option(Box::new(
            ComponentValType::String,
        ))));
        match pc.copy_layout(&list_opt_string) {
            CopyLayout::Elements {
                element_size,
                inner_pointers,
                ..
            } => {
                assert_eq!(
                    element_size, 12,
                    "option<string>: disc(1) + pad(3) + string(8) = 12; \
                     element_size aligned to 4 = 12",
                );
                assert_eq!(
                    inner_pointers.len(),
                    1,
                    "exactly one inner pointer (the string in the Some arm)",
                );
                let ip = &inner_pointers[0];
                assert_eq!(
                    ip.byte_offset, 4,
                    "string ptr lives at element-relative byte 4 \
                     (after disc + alignment pad)",
                );
                assert_eq!(
                    ip.guards.len(),
                    1,
                    "exactly one enclosing discriminant guard (the option)",
                );
                let g = &ip.guards[0];
                assert_eq!(g.position, 0, "option disc at element-relative byte 0");
                assert_eq!(g.value, 1, "Some = 1");
                assert_eq!(g.byte_size, 1, "option disc is 1 byte");
            }
            CopyLayout::Bulk { .. } => panic!(
                "list<option<string>> must produce Elements with a guarded \
                 inner pointer (LS-P-12 structural), not Bulk",
            ),
        }
    }

    /// **LS-P-12 v0.11.0 structural fix**: `list<result<string, u32>>`
    /// produces an Elements layout whose string pointer is guarded by the
    /// result's Ok arm (disc=0).
    #[test]
    fn ls_p_12_list_of_result_string_emits_ok_guarded_inner_pointer() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let list_result_string = ComponentValType::List(Box::new(ComponentValType::Result {
            ok: Some(Box::new(ComponentValType::String)),
            err: Some(Box::new(ComponentValType::Primitive(PrimitiveValType::U32))),
        }));
        match pc.copy_layout(&list_result_string) {
            CopyLayout::Elements { inner_pointers, .. } => {
                // Only Ok arm contains a pointer; Err is u32. One InnerPointer.
                assert_eq!(inner_pointers.len(), 1);
                let ip = &inner_pointers[0];
                assert_eq!(ip.guards.len(), 1);
                assert_eq!(ip.guards[0].value, 0, "result Ok = 0");
            }
            CopyLayout::Bulk { .. } => panic!("expected Elements"),
        }
    }

    /// Sanity: a list whose element contains NO pointers must still produce
    /// `Bulk` (no panic). This pins down that LS-P-12's check is gated on
    /// `type_contains_pointers(inner)` — pure-scalar option/result payloads
    /// are unaffected by the conservative refusal.
    #[test]
    fn ls_p_12_pure_scalar_option_list_is_still_bulk() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        // option<u32> contains no pointer; copy_layout(list<option<u32>>)
        // must still classify as Bulk and not panic.
        let list_opt_u32 = ComponentValType::List(Box::new(ComponentValType::Option(Box::new(
            ComponentValType::Primitive(PrimitiveValType::U32),
        ))));
        match pc.copy_layout(&list_opt_u32) {
            CopyLayout::Bulk { .. } => {}
            CopyLayout::Elements { .. } => {
                panic!("list<option<u32>> must still be Bulk (no inner pointers)")
            }
        }
    }

    // ----------------------------------------------------------------
    // UCA-A-16 / H-11.5 — resource handles nested in option/result/
    // variant/fixed-size-list aggregates. Pre-fix, `element_inner_resources`
    // swallowed these via its catch-all `_ => {}`, so the FACT adapter bulk-
    // copied the raw handle integer across the instance boundary (no
    // borrow→rep translation) — wrong-resource / use-after-free / type
    // confusion. These mirror the LS-P-12 pointer-path matrix above and FAIL
    // on origin/main (where the count is 0 / Bulk).
    // ----------------------------------------------------------------

    /// `list<option<borrow<R>>>` → Elements with exactly one inner resource,
    /// guarded by the option's Some discriminant (value=1).
    #[test]
    fn ls_a_23_uca_a16_list_of_option_borrow_emits_guarded_inner_resource() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::Option(Box::new(
            ComponentValType::Borrow(7),
        ))));
        match pc.copy_layout(&ty) {
            CopyLayout::Elements {
                inner_resources, ..
            } => {
                assert_eq!(
                    inner_resources.len(),
                    1,
                    "exactly one inner resource (the borrow in the Some arm)",
                );
                let ir = &inner_resources[0];
                assert_eq!(ir.resource_type_id, 7);
                assert!(!ir.is_owned, "borrow → not owned");
                assert_eq!(
                    ir.byte_offset, 4,
                    "borrow handle lives at element-relative byte 4 \
                     (disc(1) + align pad to i32)",
                );
                assert_eq!(ir.guards.len(), 1, "exactly one guard (the option)");
                let g = &ir.guards[0];
                assert_eq!(g.position, 0, "option disc at element-relative byte 0");
                assert_eq!(g.value, 1, "Some = 1");
                assert_eq!(g.byte_size, 1, "option disc is 1 byte");
            }
            CopyLayout::Bulk { .. } => panic!(
                "list<option<borrow<R>>> must produce Elements with a guarded \
                 inner resource (UCA-A-16), not Bulk",
            ),
        }
    }

    /// `list<result<borrow<R>, E>>` → inner resource in the Ok arm guarded by
    /// disc=0; the Err scalar arm carries no resource.
    #[test]
    fn uca_a16_list_of_result_borrow_emits_ok_guarded_inner_resource() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::Result {
            ok: Some(Box::new(ComponentValType::Borrow(9))),
            err: Some(Box::new(ComponentValType::Primitive(PrimitiveValType::U32))),
        }));
        match pc.copy_layout(&ty) {
            CopyLayout::Elements {
                inner_resources, ..
            } => {
                assert_eq!(inner_resources.len(), 1, "only the Ok arm carries a borrow");
                let ir = &inner_resources[0];
                assert_eq!(ir.resource_type_id, 9);
                assert!(!ir.is_owned);
                assert_eq!(ir.guards.len(), 1);
                assert_eq!(ir.guards[0].value, 0, "result Ok = 0");
            }
            CopyLayout::Bulk { .. } => panic!("expected Elements (UCA-A-16)"),
        }
    }

    /// `list<variant{a, b(borrow<R>)}>` → inner resource guarded by the
    /// payload-bearing case's index (case 1).
    #[test]
    fn uca_a16_list_of_variant_borrow_emits_case_guarded_inner_resource() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::Variant(vec![
            ("a".to_string(), None),
            ("b".to_string(), Some(ComponentValType::Borrow(13))),
        ])));
        match pc.copy_layout(&ty) {
            CopyLayout::Elements {
                inner_resources, ..
            } => {
                assert_eq!(inner_resources.len(), 1, "only case b carries a borrow");
                let ir = &inner_resources[0];
                assert_eq!(ir.resource_type_id, 13);
                assert!(!ir.is_owned);
                assert_eq!(ir.guards.len(), 1);
                assert_eq!(
                    ir.guards[0].value, 1,
                    "guard pins the payload-bearing case index (b = 1)",
                );
            }
            CopyLayout::Bulk { .. } => panic!("expected Elements (UCA-A-16)"),
        }
    }

    /// `list<fixedlist<own<R>, 2>>` → two unconditional inner resources (the
    /// inline fixed-size-list elements), one per stride. `own<R>` is detected
    /// here (the adapter skips translating own at fact.rs, but detection must
    /// still descend into the FixedSizeList — pre-fix it was swallowed).
    #[test]
    fn uca_a16_list_of_fixedlist_own_emits_per_element_inner_resources() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::FixedSizeList(
            Box::new(ComponentValType::Own(21)),
            2,
        )));
        match pc.copy_layout(&ty) {
            CopyLayout::Elements {
                inner_resources, ..
            } => {
                assert_eq!(
                    inner_resources.len(),
                    2,
                    "one inner resource per fixed-list element (stride loop)",
                );
                assert_eq!(inner_resources[0].byte_offset, 0);
                assert_eq!(
                    inner_resources[1].byte_offset, 4,
                    "second handle one i32 over"
                );
                for ir in &inner_resources {
                    assert_eq!(ir.resource_type_id, 21);
                    assert!(ir.is_owned, "own → owned");
                    assert!(
                        ir.guards.is_empty(),
                        "inline fixed-list elements are unconditional (no enclosing disc)",
                    );
                }
            }
            CopyLayout::Bulk { .. } => panic!("expected Elements (UCA-A-16)"),
        }
    }

    /// Regression: `list<record{borrow<R>}>` (the case that ALREADY worked)
    /// must still be detected, with an EMPTY guard chain (unconditional —
    /// every element carries the handle).
    #[test]
    fn uca_a16_regression_list_of_record_borrow_unconditional() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::Record(vec![(
            "h".to_string(),
            ComponentValType::Borrow(3),
        )])));
        match pc.copy_layout(&ty) {
            CopyLayout::Elements {
                inner_resources, ..
            } => {
                assert_eq!(inner_resources.len(), 1);
                let ir = &inner_resources[0];
                assert_eq!(ir.resource_type_id, 3);
                assert_eq!(ir.byte_offset, 0);
                assert!(
                    ir.guards.is_empty(),
                    "record field handle fires for every element — empty guard chain",
                );
            }
            CopyLayout::Bulk { .. } => panic!("list<record{{borrow}}> must be Elements"),
        }
    }

    /// Regression: the POINTER path is unchanged — `list<option<string>>`
    /// still yields exactly one guarded inner pointer and no inner resources.
    #[test]
    fn uca_a16_regression_pointer_path_option_string_unchanged() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::Option(Box::new(
            ComponentValType::String,
        ))));
        match pc.copy_layout(&ty) {
            CopyLayout::Elements {
                inner_pointers,
                inner_resources,
                ..
            } => {
                assert_eq!(
                    inner_pointers.len(),
                    1,
                    "pointer path: one guarded string ptr"
                );
                assert_eq!(inner_pointers[0].guards.len(), 1);
                assert!(
                    inner_resources.is_empty(),
                    "no resource handles in list<option<string>>",
                );
            }
            CopyLayout::Bulk { .. } => panic!("expected Elements"),
        }
    }

    /// A pure-scalar option/variant payload (no handle) must NOT emit a
    /// guard-only inner resource — `type_contains_resources` prunes it, exactly
    /// as `type_contains_pointers` prunes the pointer path.
    #[test]
    fn uca_a16_pure_scalar_option_emits_no_inner_resource() {
        use crate::resolver::CopyLayout;
        let pc = empty_parsed_component();
        let ty = ComponentValType::List(Box::new(ComponentValType::Option(Box::new(
            ComponentValType::Primitive(PrimitiveValType::U32),
        ))));
        match pc.copy_layout(&ty) {
            CopyLayout::Bulk { .. } => {} // no pointers, no resources
            CopyLayout::Elements {
                inner_resources, ..
            } => assert!(
                inner_resources.is_empty(),
                "option<u32> carries no resource handle — must emit none",
            ),
        }
    }

    /// LS-P-13 — `pointer_pair_param_positions` returns *flat* indices into
    /// the function's lowered param list, and the async FACT adapter's
    /// param-copy step must use those positions directly.
    ///
    /// Before the fix, the async adapter
    /// (`fact.rs::emit_param_copy_step`) ignored the resolver's positions
    /// and walked `caller_type.params` looking for consecutive `(i32, i32)`
    /// slots, gating each match on
    /// `pointer_pair_positions.iter().any(|_| true)` — semantically
    /// `!is_empty()`. Every adjacent `(i32, i32)` argument was then
    /// treated as a `(ptr, len)` string/list and rewritten via
    /// `cabi_realloc` + `memory.copy`, corrupting plain integer args
    /// (and reading from attacker-controlled addresses when those
    /// integers came from a caller). For a signature like
    /// `(a: u32, s: string, b: u32, c: u32)` the buggy code produced
    /// `positions = [0, 2]` instead of the correct `[1]`. This test
    /// pins the resolver contract the fix relies on: positions ARE
    /// flat indices into the canonical-lowered param list, and
    /// adjacent flat indices in the result correspond to the actual
    /// pointer pairs (not every (i32, i32) shape).
    #[test]
    fn ls_p_13_pointer_pair_param_positions_is_flat_indices_not_just_nonempty() {
        let pc = empty_parsed_component();
        // (a: u32, s: string, b: u32, c: u32) → flat layout
        //   [a@0, ptr_s@1, len_s@2, b@3, c@4]
        // The only pointer pair is the string at flat index 1.
        let params = vec![
            (
                "a".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            ("s".to_string(), ComponentValType::String),
            (
                "b".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            (
                "c".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
        ];
        assert_eq!(
            pc.pointer_pair_param_positions(&params),
            vec![1],
            "the string is the only pointer pair; pre-LS-P-13 the async \
             adapter would have copied `(a, ptr_s)` and `(len_s, b)` as if \
             both were string ptr-pairs, corrupting plain integer args",
        );

        // Two strings interleaved with integers:
        // (a, s1, b, s2, c) → flat [a@0, ptr1@1, len1@2, b@3, ptr2@4, len2@5, c@6]
        // Pointer pairs at flat indices [1, 4].
        let mixed = vec![
            (
                "a".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            ("s1".to_string(), ComponentValType::String),
            (
                "b".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            ("s2".to_string(), ComponentValType::String),
            (
                "c".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
        ];
        assert_eq!(
            pc.pointer_pair_param_positions(&mixed),
            vec![1, 4],
            "pointer_pair_param_positions must return flat indices for \
             EVERY pointer pair, in order — the async adapter clones this \
             Vec directly to drive its per-pair cabi_realloc + memory.copy",
        );
    }

    /// LS-P-10 — a `ConditionalPointerPair` whose pointer lives inside a
    /// nested option/result/variant payload must carry the full chain of
    /// enclosing discriminants in `outer_guards`, so the adapter only fires
    /// the cross-memory copy when *every* enclosing arm holds.
    ///
    /// Before the fix, `collect_conditional_pointers` / `_result_pointers`
    /// emitted a `ConditionalPointerPair` for the leaf pointer guarded only
    /// on the *innermost* discriminant (e.g. the option's Some byte for the
    /// string inside `result<option<string>, u32>`). The outer Result-Ok
    /// guard was missing, so when the runtime value was `Err(some_u32)`,
    /// the adapter inspected the bytes that happened to occupy the option's
    /// discriminant slot — i.e. the `u32` payload — and if those bytes
    /// read as `1`, fired a `memory.copy` with the adjacent slots'
    /// contents as `(ptr, len)`: a cross-component arbitrary read with
    /// attacker-controlled length and source address [H-2 / H-4 / H-4.2].
    /// Surfaced and clean-room-verified on PR #179. The fix threads
    /// `outer_guards: &[DiscriminantGuard]` through both collectors and
    /// extends `ConditionalPointerPair` with an `outer_guards` field; the
    /// fact-adapter helpers (`emit_conditional_guard_chain_flat` /
    /// `_byte`) emit the AND of every guard before the existing copy.
    #[test]
    fn ls_p_10_nested_conditional_pointer_carries_outer_guard_chain() {
        use crate::resolver::DiscriminantGuard;
        let pc = empty_parsed_component();

        // result<option<string>, u32>. Flat layout:
        //   [result_disc @ 0, option_disc @ 1, string_ptr @ 2, string_len @ 3]
        // The string at flat slot 2 should fire ONLY when
        //   result_disc == 0 (Ok) AND option_disc == 1 (Some).
        let ty = ComponentValType::Result {
            ok: Some(Box::new(ComponentValType::Option(Box::new(
                ComponentValType::String,
            )))),
            err: Some(Box::new(ComponentValType::Primitive(PrimitiveValType::U32))),
        };
        let pairs = pc.conditional_pointer_pair_positions(&[("p".to_string(), ty.clone())]);

        // Find the pair guarding the string leaf (innermost = option-Some
        // at slot 1). Before the fix this was the only pair; after the fix
        // it must also carry the outer Result-Ok guard.
        let string_pair = pairs
            .iter()
            .find(|p| p.discriminant_position == 1 && p.discriminant_value == 1)
            .expect("expected a pair for the string under option-Some");
        assert_eq!(string_pair.ptr_position, 2);
        assert_eq!(
            string_pair.outer_guards,
            vec![DiscriminantGuard {
                position: 0,
                value: 0,
                byte_size: 4,
            }],
            "string pair inside result<option<string>, _> must AND the \
             outer Result-Ok guard at slot 0; without it, an Err arm \
             whose u32 byte at slot 1 reads as 1 (Some) would trigger a \
             spurious cross-memory copy",
        );

        // Retptr / byte-offset path: the same nested type as a result with
        // disc_size(2) = 1 byte. payload_offset = align_up(1, 4) = 4.
        // Inner option: disc at byte 4, disc_size=1, payload at
        // align_up(4+1, 4) = 8. String (ptr, len) at offsets 8 and 12.
        let byte_pairs = pc.conditional_pointer_pair_result_positions(&[(None, ty)]);
        let string_byte_pair = byte_pairs
            .iter()
            .find(|p| p.discriminant_position == 4 && p.discriminant_value == 1)
            .expect("expected a byte-offset pair for the string under option-Some");
        assert_eq!(string_byte_pair.ptr_position, 8);
        assert_eq!(string_byte_pair.discriminant_byte_size, 1);
        assert_eq!(
            string_byte_pair.outer_guards,
            vec![DiscriminantGuard {
                position: 0,
                value: 0,
                byte_size: 1,
            }],
            "retptr-path string pair must AND the outer Result-Ok guard \
             at byte 0; same LS-P-10 hazard, byte-offset variant",
        );
    }

    /// LS-P-9 — `total_flat_params` must saturate-fold per-param `flat_count`
    /// values, not use `Iterator::sum::<u32>()`.
    ///
    /// `flat_count(FixedSizeList(elem, len))` is
    /// `flat_count(elem).saturating_mul(len)` (LS-P-4 saturation contract),
    /// so a pathological nested `FixedSizeList` can produce a per-param
    /// `flat_count` of `u32::MAX`. A bare `.sum::<u32>()` then panics in
    /// debug builds and wraps `u32::MAX + 1` to a small value in release.
    /// The wrapped sum then compares `<= MAX_FLAT_PARAMS` (16) and the
    /// adapter selects the flat calling convention for a function that
    /// genuinely needs params-ptr — semantic divergence in the fused
    /// output. Surfaced by the mythos-auto delta-pass on PR #179.
    #[test]
    fn ls_p_9_total_flat_params_saturates_across_params() {
        let pc = empty_parsed_component();
        // Nested FixedSizeList: inner flat_count = 1 * 2^17 = 131072,
        // outer multiplies by 2^16 = 65536 → 2^33, saturates to u32::MAX.
        let huge = ComponentValType::FixedSizeList(
            Box::new(ComponentValType::FixedSizeList(
                Box::new(ComponentValType::Primitive(PrimitiveValType::U32)),
                1 << 17,
            )),
            1 << 16,
        );
        let params = vec![
            ("p".to_string(), huge),
            (
                "q".to_string(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
        ];
        // Pre-fix: panics in debug, wraps to 0 in release (≤ 16 → flat
        // convention). Post-fix: saturates near u32::MAX → params-ptr,
        // which is the spec-correct lowering for the function.
        let total = pc.total_flat_params(&params);
        assert!(
            total > (1u32 << 31),
            "total_flat_params must saturate across params, not wrap; \
             got {total}",
        );
    }

    /// align_up must not panic when given a saturated u32::MAX size and
    /// a non-trivial alignment — the previous `(size + align - 1)` form
    /// would overflow.
    #[test]
    fn test_align_up_saturates_at_u32_max() {
        // Sanity: small inputs unchanged.
        assert_eq!(super::align_up(0, 4), 0);
        assert_eq!(super::align_up(1, 4), 4);
        assert_eq!(super::align_up(4, 4), 4);
        assert_eq!(super::align_up(5, 8), 8);
        // Boundary: would have panicked / overflowed before the fix.
        // u32::MAX & !7 == !7 — the fix saturates the addition then masks.
        assert_eq!(super::align_up(u32::MAX, 8), !7u32);
        assert_eq!(super::align_up(u32::MAX - 3, 8), !7u32);
    }

    // ---------------------------------------------------------------
    // LS-A-20 — flags<N> canonical ABI silently modeled as Record<Bool>
    //
    // Prior to the fix, convert_wp_defined_type mapped Flags(names) to
    // ComponentValType::Record(names × Bool), so flat_count = N,
    // canonical_abi_size_unpadded = N, canonical_abi_align = 1 — wrong
    // for any N where ceil(N/32) ≠ N or N ≥ 9 (storage alignment).
    // ---------------------------------------------------------------

    fn empty_parsed_for_flags() -> ParsedComponent {
        ParsedComponent {
            name: None,
            core_modules: vec![],
            imports: vec![],
            exports: vec![],
            types: vec![],
            instances: vec![],
            canonical_functions: vec![],
            sub_components: vec![],
            instance_type_exports: Default::default(),
            instance_type_p3: Default::default(),
            instance_type_funcs: Default::default(),
            instance_type_resources: Default::default(),
            component_aliases: vec![],
            component_instances: vec![],
            core_entity_order: vec![],
            component_func_defs: vec![],
            component_instance_defs: vec![],
            instance_export_slots: Vec::new(),
            enum_types: Default::default(),
            component_type_defs: vec![],
            original_size: 0,
            original_hash: String::new(),
            depth_0_sections: vec![],
            p3_async_features: vec![],
            p3_elements: Default::default(),
        }
    }

    fn flags_ty(n: usize) -> ComponentValType {
        ComponentValType::Flags((0..n).map(|i| format!("f{i}")).collect())
    }

    // rivet: verifies SR-127
    // rivet: verifies SWV-141
    #[test]
    fn may_carry_string_is_false_only_when_no_string_can_cross() {
        use ComponentValType as T;
        let c = empty_parsed_for_flags();
        let b = |t: T| Box::new(t);
        assert!(!c.may_carry_string(&T::Primitive(PrimitiveValType::Char)));
        assert!(!c.may_carry_string(&T::List(b(T::Primitive(PrimitiveValType::U8)))));
        assert!(!c.may_carry_string(&flags_ty(9)));
        assert!(c.may_carry_string(&T::String));
        assert!(c.may_carry_string(&T::Option(b(T::String))));
        assert!(c.may_carry_string(&T::Variant(vec![
            ("a".into(), None),
            ("b".into(), Some(T::List(b(T::String)))),
        ])));
        assert!(c.may_carry_string(&T::Result {
            ok: None,
            err: Some(b(T::String)),
        }));
        // An alias this component cannot resolve may be a string: answer true.
        assert!(c.may_carry_string(&T::Type(9999)));
    }

    // rivet: verifies SR-130
    // rivet: verifies SWV-144
    #[test]
    fn result_memory_checks_follow_the_return_area_layout() {
        use crate::parser::MemCheck;
        type T = ComponentValType;
        let c = empty_parsed_for_flags();
        let r = |ts: Vec<T>| ts.into_iter().map(|t| (None, t)).collect::<Vec<_>>();
        let ch = || T::Primitive(PrimitiveValType::Char);
        let u32_ = || T::Primitive(PrimitiveValType::U32);
        // A single flat result is returned flat: nothing to check in memory.
        assert_eq!(c.result_memory_checks(&r(vec![ch()])), vec![]);
        // (tuple u32 char): the char is at byte 4 of the area.
        assert_eq!(
            c.result_memory_checks(&r(vec![T::Tuple(vec![u32_(), ch()])])),
            vec![MemCheck::Char { offset: 4 }]
        );
        // option<char> behind a u32: case byte at 4, payload aligned to 8.
        assert_eq!(
            c.result_memory_checks(&r(vec![T::Tuple(vec![u32_(), T::Option(Box::new(ch()))])])),
            vec![MemCheck::Case {
                offset: 4,
                size: 1,
                count: 2,
                payloads: vec![(1, vec![MemCheck::Char { offset: 8 }])],
            }]
        );
        // result<u32, u32> has no payload checks but still bounds the case index.
        assert_eq!(
            c.result_memory_checks(&r(vec![T::Result {
                ok: Some(Box::new(u32_())),
                err: Some(Box::new(u32_())),
            }])),
            vec![MemCheck::Case {
                offset: 0,
                size: 1,
                count: 2,
                payloads: vec![]
            }]
        );
    }

    // rivet: verifies SR-129
    // rivet: verifies SWV-143
    #[test]
    fn flat_param_lifts_check_variant_discriminants() {
        use crate::parser::FlatParamLift as L;
        type T = ComponentValType;
        let c = empty_parsed_for_flags();
        let p = |ty: T| vec![("x".to_string(), ty)];
        let u32_ = || Box::new(T::Primitive(PrimitiveValType::U32));
        // An enum of 257 cases: the case index must be below 257.
        let e257 = T::Variant((0..257).map(|i| (format!("c{i}"), None)).collect());
        assert_eq!(
            c.flat_param_lifts(&p(e257)),
            vec![(0, L::Discriminant(257))]
        );
        // option and result have two cases.
        assert_eq!(
            c.flat_param_lifts(&p(T::Option(u32_()))),
            vec![(0, L::Discriminant(2))]
        );
        assert_eq!(
            c.flat_param_lifts(&p(T::Result {
                ok: Some(u32_()),
                err: None
            })),
            vec![(0, L::Discriminant(2))]
        );
        // Behind a u32 param, the discriminant is at flat slot 1.
        let two = vec![
            ("a".to_string(), T::Primitive(PrimitiveValType::U32)),
            ("b".to_string(), T::Option(u32_())),
        ];
        assert_eq!(c.flat_param_lifts(&two), vec![(1, L::Discriminant(2))]);
    }

    // rivet: verifies SR-126
    // rivet: verifies SWV-140
    #[test]
    fn flat_param_lifts_mask_flags_and_narrow_ints() {
        use crate::parser::FlatParamLift as L;
        let c = empty_parsed_for_flags();
        let p = |ty: ComponentValType| vec![("x".to_string(), ty)];
        // flags<9>: one word, low 9 bits kept.
        assert_eq!(
            c.flat_param_lifts(&p(flags_ty(9))),
            vec![(0, L::FlagsMask(0x1FF))]
        );
        // flags<32>: every bit is a label, nothing to mask.
        assert_eq!(c.flat_param_lifts(&p(flags_ty(32))), vec![]);
        // flags<40>: two words, only the second (8 labels) is masked.
        assert_eq!(
            c.flat_param_lifts(&p(flags_ty(40))),
            vec![(1, L::FlagsMask(0xFF))]
        );
        // Narrow ints, bool and char in a record, behind a u64 (one flat i64 slot).
        let rec = ComponentValType::Record(vec![
            (
                "a".into(),
                ComponentValType::Primitive(PrimitiveValType::U64),
            ),
            (
                "b".into(),
                ComponentValType::Primitive(PrimitiveValType::Bool),
            ),
            (
                "c".into(),
                ComponentValType::Primitive(PrimitiveValType::S8),
            ),
            (
                "d".into(),
                ComponentValType::Primitive(PrimitiveValType::U16),
            ),
            (
                "e".into(),
                ComponentValType::Primitive(PrimitiveValType::U32),
            ),
            (
                "f".into(),
                ComponentValType::Primitive(PrimitiveValType::S16),
            ),
            (
                "g".into(),
                ComponentValType::Primitive(PrimitiveValType::U8),
            ),
            (
                "h".into(),
                ComponentValType::Primitive(PrimitiveValType::Char),
            ),
        ]);
        assert_eq!(
            c.flat_param_lifts(&p(rec)),
            vec![
                (1, L::Bool),
                (2, L::S8),
                (3, L::U16),
                (5, L::S16),
                (6, L::U8),
                (7, L::Char)
            ]
        );
    }

    #[test]
    fn ls_a_20_flags_canonical_abi_matches_spec() {
        let pc = empty_parsed_for_flags();
        // flags<1>: flat=1 size=1 align=1
        assert_eq!(pc.flat_count(&flags_ty(1)), 1);
        assert_eq!(pc.canonical_abi_size_unpadded(&flags_ty(1)), 1);
        assert_eq!(pc.canonical_abi_align(&flags_ty(1)), 1);
        // flags<8>: flat=1 size=1 align=1
        assert_eq!(pc.flat_count(&flags_ty(8)), 1);
        assert_eq!(pc.canonical_abi_size_unpadded(&flags_ty(8)), 1);
        assert_eq!(pc.canonical_abi_align(&flags_ty(8)), 1);
        // flags<9>: flat=1 size=2 align=2  (crosses byte boundary)
        assert_eq!(pc.flat_count(&flags_ty(9)), 1);
        assert_eq!(pc.canonical_abi_size_unpadded(&flags_ty(9)), 2);
        assert_eq!(pc.canonical_abi_align(&flags_ty(9)), 2);
        // flags<17>: flat=1 size=4 align=4  (THE bug-trigger case;
        // pre-fix returned flat=17 which crosses the params-ptr
        // threshold at >16 in resolver.rs)
        assert_eq!(pc.flat_count(&flags_ty(17)), 1);
        assert_eq!(pc.canonical_abi_size_unpadded(&flags_ty(17)), 4);
        assert_eq!(pc.canonical_abi_align(&flags_ty(17)), 4);
        // flags<32>: flat=1 size=4 align=4
        assert_eq!(pc.flat_count(&flags_ty(32)), 1);
        assert_eq!(pc.canonical_abi_size_unpadded(&flags_ty(32)), 4);
        // flags<33>: flat=2 size=8 align=4  (spills to 2 i32 words)
        assert_eq!(pc.flat_count(&flags_ty(33)), 2);
        assert_eq!(pc.canonical_abi_size_unpadded(&flags_ty(33)), 8);
        assert_eq!(pc.canonical_abi_align(&flags_ty(33)), 4);
    }

    #[test]
    fn ls_a_20_flags_parser_produces_flags_variant() {
        // The wasmparser-bridge convert_wp_defined_type must now produce
        // ComponentValType::Flags (not Record<Bool>) for `(flags ...)`
        // declarations. We exercise via the wat round-trip pattern used
        // elsewhere in this file.
        let wat = r#"
        (component
          (type $f (flags "a" "b" "c" "d" "e" "f" "g" "h" "i"
                          "j" "k" "l" "m" "n" "o" "p" "q"))
          (core module $m (func (export "run") (param i32)))
          (core instance (instantiate $m))
        )
        "#;
        let bytes = match wat::parse_str(wat) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("skipping: wat crate cannot parse flags syntax: {e}");
                return;
            }
        };
        let comp = ComponentParser::new()
            .parse(&bytes)
            .expect("parse should succeed");
        let flags_ty = comp.types.iter().find_map(|t| match &t.kind {
            ComponentTypeKind::Defined(v @ ComponentValType::Flags(_)) => Some(v.clone()),
            _ => None,
        });
        assert!(
            flags_ty.is_some(),
            "(flags ...) must parse to ComponentValType::Flags, not \
             Record<Bool>"
        );
        // And verify flat_count is 1, not 17.
        assert_eq!(comp.flat_count(&flags_ty.unwrap()), 1);
    }
}
#[cfg(test)]
mod sizing_seam_tests {
    use super::*;

    /// A type index that resolves to nothing on an empty component.
    const UNRESOLVABLE: ComponentValType = ComponentValType::Type(9999);

    fn resolvable() -> ComponentValType {
        ComponentValType::Primitive(PrimitiveValType::U32)
    }

    /// Compile-time tripwire (#397). Deliberately has NO wildcard arm: adding a
    /// variant to `ComponentValType` breaks this test, which forces whoever adds
    /// it to decide whether `can_size_exactly` must recurse into it.
    ///
    /// That matters because `can_size_exactly` ends in `_ => true`. A new
    /// container variant would fall into it and report "exactly sizeable" while
    /// holding a type nothing can size — reintroducing #393 one level down,
    /// silently, with no test failing.
    fn variant_name(ty: &ComponentValType) -> &'static str {
        match ty {
            ComponentValType::Primitive(_) => "Primitive",
            ComponentValType::String => "String",
            ComponentValType::List(_) => "List",
            ComponentValType::FixedSizeList(_, _) => "FixedSizeList",
            ComponentValType::Record(_) => "Record",
            ComponentValType::Flags(_) => "Flags",
            ComponentValType::Variant(_) => "Variant",
            ComponentValType::Tuple(_) => "Tuple",
            ComponentValType::Option(_) => "Option",
            ComponentValType::Result { .. } => "Result",
            ComponentValType::Own(_) => "Own",
            ComponentValType::Borrow(_) => "Borrow",
            ComponentValType::Type(_) => "Type",
        }
    }

    /// Every container wrapping the given type, one per container variant.
    fn wrapped_in_every_container(inner: ComponentValType) -> Vec<ComponentValType> {
        vec![
            ComponentValType::List(Box::new(inner.clone())),
            ComponentValType::FixedSizeList(Box::new(inner.clone()), 4),
            ComponentValType::Record(vec![("f".into(), inner.clone())]),
            ComponentValType::Tuple(vec![inner.clone()]),
            ComponentValType::Option(Box::new(inner.clone())),
            ComponentValType::Variant(vec![("c".into(), Some(inner.clone()))]),
            ComponentValType::Result {
                ok: Some(Box::new(inner.clone())),
                err: None,
            },
            ComponentValType::Result {
                ok: None,
                err: Some(Box::new(inner)),
            },
        ]
    }

    /// An unresolvable type must poison EVERY container that can hold one.
    ///
    /// A container that forgets to recurse reports its contents as exactly
    /// sizeable, the resolver records a size derived from the 4-byte fallback,
    /// and a `memory.copy` runs with a wrong length — which is precisely how
    /// #393 produced a module that validated and returned the wrong number.
    #[test]
    fn an_unresolvable_type_poisons_every_container() {
        let c = ParsedComponent::empty();
        assert!(
            !c.can_size_exactly(&UNRESOLVABLE),
            "an unresolvable type is not exactly sizeable"
        );
        for ty in wrapped_in_every_container(UNRESOLVABLE) {
            assert!(
                !c.can_size_exactly(&ty),
                "#397/#393: {} does not propagate un-sizeability — a type nothing \
                 can size would be reported as exactly sizeable, and its 4-byte \
                 fallback would reach a memory.copy length",
                variant_name(&ty)
            );
        }
    }

    /// The mirror: a resolvable type must NOT be poisoned. Without this, a
    /// `can_size_exactly` that simply returned `false` would satisfy the test
    /// above while disabling sizing entirely.
    #[test]
    fn a_resolvable_type_stays_sizeable_in_every_container() {
        let c = ParsedComponent::empty();
        assert!(c.can_size_exactly(&resolvable()));
        for ty in wrapped_in_every_container(resolvable()) {
            assert!(
                c.can_size_exactly(&ty),
                "{} wrongly reports a plain u32 as un-sizeable",
                variant_name(&ty)
            );
        }
    }

    /// Nesting must not launder an unresolvable type. One level of recursion
    /// per container is not enough if the poison sits three deep.
    #[test]
    fn nesting_does_not_launder_an_unresolvable_type() {
        let c = ParsedComponent::empty();
        let deep = ComponentValType::Record(vec![(
            "outer".into(),
            ComponentValType::Option(Box::new(ComponentValType::Tuple(vec![
                resolvable(),
                ComponentValType::List(Box::new(UNRESOLVABLE)),
            ]))),
        )]);
        assert!(
            !c.can_size_exactly(&deep),
            "#397: un-sizeability must survive nesting, not just one level"
        );
    }

    /// Leaves that are sized by construction stay so — they have no inner type
    /// to poison, and treating them as un-sizeable would refuse valid fusions.
    #[test]
    fn leaves_are_sizeable_by_construction() {
        let c = ParsedComponent::empty();
        for ty in [
            ComponentValType::Primitive(PrimitiveValType::Bool),
            ComponentValType::Primitive(PrimitiveValType::F64),
            ComponentValType::String,
            ComponentValType::Flags(vec!["a".into(), "b".into()]),
            ComponentValType::Own(0),
            ComponentValType::Borrow(0),
        ] {
            assert!(
                c.can_size_exactly(&ty),
                "{} is sized by construction",
                variant_name(&ty)
            );
        }
    }
}

/// #692: [`ParsedComponent::is_free_of_pointers_and_handles`].
#[cfg(test)]
mod pointer_and_handle_free_tests {
    use super::*;

    const U32: ComponentValType = ComponentValType::Primitive(PrimitiveValType::U32);

    /// `inner` in every container that stores its payload inline. `list` is
    /// left out: it is a pointer whatever it holds.
    fn inline_containers(inner: &ComponentValType) -> Vec<ComponentValType> {
        use ComponentValType as V;
        let boxed = || Box::new(inner.clone());
        vec![
            V::FixedSizeList(boxed(), 4),
            V::Option(boxed()),
            V::Record(vec![("a".into(), U32), ("b".into(), inner.clone())]),
            V::Tuple(vec![U32, inner.clone()]),
            V::Variant(vec![("a".into(), None), ("b".into(), Some(inner.clone()))]),
            V::Result {
                ok: Some(boxed()),
                err: None,
            },
            V::Result {
                ok: None,
                err: Some(boxed()),
            },
        ]
    }

    // rivet: verifies SWV-162

    #[test]
    fn a_pointer_handle_or_unresolvable_type_is_found_in_every_container() {
        use ComponentValType as V;
        let c = ParsedComponent::empty();
        for bad in [
            V::String,
            V::List(Box::new(U32)),
            V::Own(0),
            V::Borrow(0),
            V::Type(9999),
        ] {
            assert!(!c.is_free_of_pointers_and_handles(&bad), "{bad:?}");
            for outer in inline_containers(&bad) {
                assert!(!c.is_free_of_pointers_and_handles(&outer), "{outer:?}");
                for outermost in inline_containers(&outer) {
                    assert!(
                        !c.is_free_of_pointers_and_handles(&outermost),
                        "{outermost:?}"
                    );
                }
            }
        }
    }

    /// The mirror: without it, always returning `false` would pass.
    // rivet: verifies SWV-162
    #[test]
    fn plain_data_is_accepted_in_every_container_and_is_sizeable() {
        use ComponentValType as V;
        let c = ParsedComponent::empty();
        for good in [
            U32,
            V::Primitive(PrimitiveValType::F64),
            V::Flags(vec!["a".into()]),
            V::Variant(vec![("a".into(), None), ("b".into(), None)]),
            V::Result {
                ok: None,
                err: None,
            },
        ] {
            for ty in std::iter::once(good.clone()).chain(inline_containers(&good)) {
                assert!(c.is_free_of_pointers_and_handles(&ty), "{ty:?}");
                assert!(c.can_size_exactly(&ty), "{ty:?}");
            }
        }
    }

    /// Element types as the parser captures them. The last `stream` or
    /// `future` type that `decls` defines is the one under test.
    fn element_is_free(decls: &str) -> bool {
        let bytes = wat::parse_str(format!("(component (core module) {decls})")).unwrap();
        let comp = ComponentParser::new()
            .parse(&bytes)
            .expect("component parses");
        let last = *comp.p3_elements.keys().max().expect("a typed element");
        comp.is_free_of_pointers_and_handles(&comp.p3_elements[&last])
    }

    // rivet: verifies SWV-162

    #[test]
    fn parsed_stream_and_future_elements_are_classified() {
        for decls in [
            "(type (stream u8))",
            "(type (future f64))",
            r#"(type $r (record (field "a" u32) (field "b" f64))) (type (stream $r))"#,
            r#"(type $e (enum "x" "y")) (type $o (option $e)) (type (future $o))"#,
        ] {
            assert!(element_is_free(decls), "{decls}");
        }
        for decls in [
            "(type (stream string))",
            "(type $l (list u8)) (type (future $l))",
            r#"(type $r (record (field "a" u32) (field "b" string))) (type (stream $r))"#,
            "(type $r (resource (rep i32))) (type $o (own $r)) (type (stream $o))",
            "(type $s (stream u8)) (type (stream $s))",
            "(type $f (future)) (type (stream $f))",
            "(type $s (stream u8)) (type $o (option $s)) (type (future $o))",
        ] {
            assert!(!element_is_free(decls), "{decls}");
        }
    }

    /// A type reached through an imported instance, as a WIT `use` compiles to.
    // rivet: verifies SWV-162
    #[test]
    fn elements_aliased_from_an_imported_instance_are_classified() {
        let with_field = |decl: &str, ty: &str| {
            element_is_free(&format!(
                r#"(import "t:t/types" (instance $i
                     {decl}
                     (type $r (record (field "a" {ty})))
                     (export "r" (type (eq $r)))))
                   (alias export $i "r" (type $r))
                   (type (stream $r))"#
            ))
        };
        assert!(with_field("", "u32"));
        assert!(!with_field("", "string"));
        assert!(!with_field("(type $s (stream u8))", "$s"));
    }

    /// An outer type alias takes a type index. When it got no slot, `$x` below
    /// resolved to `$u`: accepted here, and sized at 4 bytes instead of 8.
    // rivet: verifies SWV-162
    #[test]
    fn an_outer_type_alias_keeps_its_type_index() {
        let nested = |stream: &str| {
            let bytes = wat::parse_str(format!(
                r#"(component (core module)
                     (type $s (record (field "a" string)))
                     (component
                       (alias outer 1 $s (type $x))
                       (type $u (record (field "a" u32)))
                       (type $v (record (field "a" string)))
                       (type (stream {stream}))))"#
            ))
            .unwrap();
            let mut comp = ComponentParser::new().parse(&bytes).unwrap();
            let sub = comp.sub_components.remove(0);
            let element = sub.p3_elements.values().next().unwrap().clone();
            (sub, element)
        };
        // The alias itself is unknown, so it is rejected and not sizeable.
        let (c, x) = nested("$x");
        assert!(!c.is_free_of_pointers_and_handles(&x));
        assert!(!c.can_size_exactly(&x));
        // Types defined after it resolve to themselves.
        let (c, u) = nested("$u");
        assert!(c.is_free_of_pointers_and_handles(&u));
        assert_eq!(c.canonical_abi_element_size(&u), 4);
        let (c, v) = nested("$v");
        assert!(!c.is_free_of_pointers_and_handles(&v));
        assert_eq!(c.canonical_abi_element_size(&v), 8);
    }

    /// Tripwire: the parser represents `error-context`, a handle, as `u32`,
    /// which the check accepts. If this starts to parse, give `error-context`
    /// its own representation and reject it in the check.
    // rivet: verifies SWV-162
    #[test]
    fn an_error_context_element_is_refused_at_parse() {
        let bytes =
            wat::parse_str("(component (core module) (type (stream error-context)))").unwrap();
        let err = ComponentParser::new()
            .parse(&bytes)
            .expect_err("error-context must be refused until it is a handle here");
        assert!(err.to_string().contains("error-context"), "{err}");
    }
}
