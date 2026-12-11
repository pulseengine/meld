//! Resource ownership graph for multi-component resource handle routing.
//!
//! The component composition forms a directed acyclic graph where resources
//! flow from defining components through re-exporting intermediates to
//! consumers. This module builds that graph and provides O(1) queries for:
//!
//! - Does a component define (own) a resource? → `defines_resource(comp, resource)`
//! - Which component defines a given resource? → `resource_definer(resource)`
//! - Is a component a re-exporter for a resource? → `is_reexporter(comp, resource)`

use petgraph::graph::{DiGraph, NodeIndex};
use petgraph::visit::EdgeRef;
use std::collections::HashMap;

/// A node in the resource ownership graph.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum GraphNode {
    /// A flattened component (by index).
    Component(usize),
    /// A resource type identified by (interface_name, resource_name).
    Resource(String, String),
}

/// An edge in the resource ownership graph.
#[derive(Debug, Clone)]
pub enum GraphEdge {
    /// Component defines/owns this resource (has canonical ResourceRep).
    Defines,
    /// Component imports this resource from another component.
    ImportsFrom,
    /// Component re-exports this resource (imports AND exports same interface).
    Reexports,
    /// Component A's import is resolved to component B's export for this interface.
    ResolvesTo { interface: String },
}

/// Which `[resource-*]` prefix a core import carries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ResourcePrefixKind {
    Rep,
    New,
    Drop,
}

/// The resource ownership graph.
pub struct ResourceGraph {
    graph: DiGraph<GraphNode, GraphEdge>,
    /// Quick lookup: component index → node index
    comp_nodes: HashMap<usize, NodeIndex>,
    /// Quick lookup: (interface, resource) → node index
    resource_nodes: HashMap<(String, String), NodeIndex>,
    /// Cache: (comp_idx, resource_key) → defines?
    defines_cache: HashMap<(usize, String, String), bool>,
    /// Cache: (interface, resource) → defining comp_idx
    definer_cache: HashMap<(String, String), Option<usize>>,
}

impl Clone for ResourceGraph {
    fn clone(&self) -> Self {
        Self {
            graph: self.graph.clone(),
            comp_nodes: self.comp_nodes.clone(),
            resource_nodes: self.resource_nodes.clone(),
            defines_cache: self.defines_cache.clone(),
            definer_cache: self.definer_cache.clone(),
        }
    }
}

impl std::fmt::Debug for ResourceGraph {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ResourceGraph")
            .field("nodes", &self.graph.node_count())
            .field("edges", &self.graph.edge_count())
            .field("defines_cache", &self.defines_cache)
            .field("definer_cache", &self.definer_cache)
            .finish()
    }
}

impl ResourceGraph {
    /// Build the resource graph from resolved imports and parsed components.
    ///
    /// `resolved_imports` maps (importer_comp, import_name) → (exporter_comp, export_name).
    /// `components` provides the parsed component data for canonical function detection.
    pub fn build(
        resolved_imports: &HashMap<(usize, String), (usize, String)>,
        components: &[crate::parser::ParsedComponent],
    ) -> Self {
        let mut graph = DiGraph::new();
        let mut comp_nodes = HashMap::new();
        let mut resource_nodes = HashMap::new();

        // Create component nodes
        for i in 0..components.len() {
            let idx = graph.add_node(GraphNode::Component(i));
            comp_nodes.insert(i, idx);
        }

        // Create resolution edges (comp A imports from comp B)
        for ((from_comp, import_name), (to_comp, _export_name)) in resolved_imports {
            if from_comp == to_comp {
                continue;
            }
            if let (Some(&from_node), Some(&to_node)) =
                (comp_nodes.get(from_comp), comp_nodes.get(to_comp))
            {
                graph.add_edge(
                    from_node,
                    to_node,
                    GraphEdge::ResolvesTo {
                        interface: import_name.clone(),
                    },
                );
            }
        }

        // Detect which components define vs import resources.
        // A component "defines" a resource if it has canonical ResourceRep entries
        // that can be traced through its core instances (Step 4 in the old approach).
        // A component that only has ResourceNew (no ResourceRep) re-exports.
        for (comp_idx, comp) in components.iter().enumerate() {
            let has_rep = comp
                .canonical_functions
                .iter()
                .any(|e| matches!(e, crate::parser::CanonicalEntry::ResourceRep { .. }));
            let has_new = comp
                .canonical_functions
                .iter()
                .any(|e| matches!(e, crate::parser::CanonicalEntry::ResourceNew { .. }));

            if has_rep || has_new {
                // This component participates in resource handling.
                // Determine which resources it handles by scanning core module imports.
                //
                // LS-A-18: also register a resource node for any
                // [resource-drop]X import even if X is a *foreign*
                // resource that the component neither reps nor news.
                // Prior to the fix, drop-only imports against foreign
                // resources were silently invisible to the graph (the
                // second pass that strips [resource-drop] only fires
                // when `!has_any_canon`), so the merger would route
                // the drop to a wrong handle table.
                for module in &comp.core_modules {
                    for imp in &module.imports {
                        if let crate::parser::ImportKind::Function(_) = &imp.kind {
                            let (prefix, kind) =
                                if let Some(rn) = imp.name.strip_prefix("[resource-rep]") {
                                    (rn, ResourcePrefixKind::Rep)
                                } else if let Some(rn) = imp.name.strip_prefix("[resource-new]") {
                                    (rn, ResourcePrefixKind::New)
                                } else if let Some(rn) = imp.name.strip_prefix("[resource-drop]") {
                                    (rn, ResourcePrefixKind::Drop)
                                } else {
                                    continue;
                                };

                            let interface = imp.module.clone();
                            let resource_name = prefix.to_string();
                            let resource_key = (interface.clone(), resource_name.clone());

                            // Ensure resource node exists
                            let resource_node =
                                *resource_nodes.entry(resource_key).or_insert_with(|| {
                                    graph.add_node(GraphNode::Resource(
                                        interface.clone(),
                                        resource_name.clone(),
                                    ))
                                });

                            if let Some(&comp_node) = comp_nodes.get(&comp_idx) {
                                match kind {
                                    ResourcePrefixKind::Rep if has_rep => {
                                        // Canonical ResourceRep AND imports [resource-rep]
                                        // → it defines this resource
                                        graph.add_edge(
                                            comp_node,
                                            resource_node,
                                            GraphEdge::Defines,
                                        );
                                    }
                                    ResourcePrefixKind::New if !has_rep && has_new => {
                                        // Only ResourceNew, no ResourceRep → re-exporter
                                        graph.add_edge(
                                            comp_node,
                                            resource_node,
                                            GraphEdge::Reexports,
                                        );
                                    }
                                    _ => {
                                        // Includes:
                                        //   - [resource-drop]X imports (foreign
                                        //     resource being dropped — pure
                                        //     consumer of X)
                                        //   - Rep / New imports that don't
                                        //     match the canonical entries
                                        //     (also pure consumer behavior)
                                        graph.add_edge(
                                            comp_node,
                                            resource_node,
                                            GraphEdge::ImportsFrom,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Also mark components that import resource interfaces but have no
        // canonical entries (pure consumers like the runner).
        for (comp_idx, comp) in components.iter().enumerate() {
            let has_any_canon = comp.canonical_functions.iter().any(|e| {
                matches!(
                    e,
                    crate::parser::CanonicalEntry::ResourceRep { .. }
                        | crate::parser::CanonicalEntry::ResourceNew { .. }
                )
            });
            if !has_any_canon {
                for module in &comp.core_modules {
                    for imp in &module.imports {
                        if let crate::parser::ImportKind::Function(_) = &imp.kind {
                            let rn = if let Some(rn) = imp.name.strip_prefix("[resource-rep]") {
                                rn
                            } else if let Some(rn) = imp.name.strip_prefix("[resource-new]") {
                                rn
                            } else if let Some(rn) = imp.name.strip_prefix("[resource-drop]") {
                                rn
                            } else {
                                continue;
                            };

                            let interface = imp.module.clone();
                            let resource_key = (interface.clone(), rn.to_string());
                            let resource_node =
                                *resource_nodes.entry(resource_key).or_insert_with(|| {
                                    graph.add_node(GraphNode::Resource(
                                        interface.clone(),
                                        rn.to_string(),
                                    ))
                                });

                            if let Some(&comp_node) = comp_nodes.get(&comp_idx) {
                                graph.add_edge(comp_node, resource_node, GraphEdge::ImportsFrom);
                            }
                        }
                    }
                }
            }
        }

        // Build caches using composition DAG.
        // A component DEFINES a resource if:
        // 1. It has a Defines edge to the resource node (canonical ResourceRep), OR
        // 2. It exports the resource's interface but does NOT import it
        //    (terminal exporter in the composition chain = the definer).
        let mut defines_cache = HashMap::new();
        // #467: `definer_cache` is NOT filled incrementally. Several components
        // can qualify as the definer of one `(interface, resource)` (e.g. a
        // component and the component that wraps/re-exports it both carry a
        // `ResourceRep`), and the passes below walk `HashMap`s, so a
        // `.insert`/`.or_insert` here would let hash order pick the winner.
        // The cache is derived once, order-independently, after the
        // re-exporter removal step (see "Derive `definer_cache`" below).

        // Collect components with Defines edges (candidates, may include re-exporters)
        let mut defines_candidates: HashMap<(usize, String, String), bool> = HashMap::new();
        for ((iface, rn), &resource_node) in &resource_nodes {
            for edge in graph.edges_directed(resource_node, petgraph::Direction::Incoming) {
                if matches!(edge.weight(), GraphEdge::Defines)
                    && let GraphNode::Component(idx) = graph[edge.source()]
                {
                    defines_candidates.insert((idx, iface.clone(), rn.clone()), true);
                }
            }
        }

        // #295 (LS-A-17 hardening): the set of `(iface, rn)` resources that
        // have a rep-backed `Defines` candidate (a canonical `ResourceRep`
        // holder). The export-inferred terminal-exporter pass below runs with
        // `.insert(...)` BEFORE the rep-backed candidates are merged in with
        // `.or_insert(...)`, so without this guard an export-name terminal
        // component holding NO rep could silently override a genuine rep-backed
        // definer for the same resource. Rep-backed `Defines` is AUTHORITATIVE;
        // export-inference must fill ONLY the genuine no-rep (flattened-
        // canonical) case it exists for. Reachability to a live misroute was
        // refuted (#295); this is robustness hardening, behaviour-unchanged
        // where the terminal exporter IS the rep holder.
        //
        // The interface is normalised by stripping any `[export]` prefix, so
        // the membership check below is `[export]`-prefix-INSENSITIVE — matching
        // the bare/`[export]` variant lookups in `defines_resource` /
        // `resource_definer`. Without this, a rep holder registered under
        // `svc:lib/api` would not match a terminal whose resource node is keyed
        // `[export]svc:lib/api` (a distinct map key), defeating the guard in the
        // `[export]`-alias case (mythos-auto finding on PR #296).
        let rep_backed_resources: std::collections::HashSet<(String, String)> = defines_candidates
            .keys()
            .map(|(_idx, iface, rn)| {
                (
                    iface.strip_prefix("[export]").unwrap_or(iface).to_string(),
                    rn.clone(),
                )
            })
            .collect();

        // Second pass: use ResolvesTo edges for definer detection.
        // For each interface, find the terminal component — the one that
        // exports but doesn't import (no outgoing ResolvesTo for this interface).
        // This handles cases where canonical_functions is empty after flattening.
        for ((_from_comp, import_name), (to_comp, _)) in resolved_imports {
            // Determine whether `to_comp` is a re-exporter for *this
            // specific interface* (i.e. it imports an interface that
            // carries the resources we're about to attribute) or a
            // terminal definer.
            //
            // Prior to the LS-A-17 fix this check ran
            // `resource_nodes.keys().any(...)` against ANY iface, so
            // any consumer that imported `wasi:io/poll` alongside the
            // app's resources would mis-classify the app's true
            // definer as a re-exporter. The fix scopes the check to
            // `import_name` (and its `[export]`-prefixed variants).
            let to_also_imports_resource = resolved_imports.keys().any(|(comp, iname)| {
                *comp == *to_comp
                    && (iname == import_name
                        || iname.strip_prefix("[export]") == Some(import_name.as_str())
                        || import_name.strip_prefix("[export]") == Some(iname.as_str()))
                    && resource_nodes.keys().any(|(ri, _)| {
                        ri == iname || ri.strip_prefix("[export]") == Some(iname.as_str())
                    })
            });
            if !to_also_imports_resource {
                // Terminal exporter — true definer
                for (iface, rn) in resource_nodes.keys() {
                    let iface_matches = iface == import_name
                        || iface.strip_prefix("[export]") == Some(import_name.as_str());
                    // #295: skip export-inferred attribution for any resource
                    // that already has a rep-backed `Defines` candidate — the
                    // rep holder is the authoritative definer and is merged in
                    // below. Only attribute the export terminal for the genuine
                    // no-rep case. The interface is `[export]`-normalised to
                    // match how `rep_backed_resources` is keyed (PR #296 finding).
                    let norm_iface = iface.strip_prefix("[export]").unwrap_or(iface);
                    if iface_matches
                        && !rep_backed_resources.contains(&(norm_iface.to_string(), rn.clone()))
                    {
                        defines_cache.insert((*to_comp, iface.clone(), rn.clone()), true);
                    }
                }
            }
        }

        // Merge: candidates from first pass that weren't overridden by second pass
        for (idx, iface, rn) in defines_candidates.keys() {
            defines_cache
                .entry((*idx, iface.clone(), rn.clone()))
                .or_insert(true);
        }

        // Every resource that had at least one definer candidate. A resource
        // whose candidates are ALL removed below keeps an explicit `None`
        // entry (an exact-key miss would otherwise fall through to the
        // `[export]`-variant lookups in `resource_definer`).
        let candidate_resources: std::collections::BTreeSet<(String, String)> = defines_cache
            .keys()
            .map(|(_idx, iface, rn)| (iface.clone(), rn.clone()))
            .collect();

        // Remove defines entries for components that also import the SAME
        // resource interface (they're re-exporters, not definers).
        // Only remove entries whose interface matches the imported one.
        for (from_comp, import_name) in resolved_imports.keys() {
            let matching_resource_ifaces: Vec<_> = resource_nodes
                .keys()
                .filter(|(ri, _)| {
                    ri == import_name
                        || ri.strip_prefix("[export]") == Some(import_name.as_str())
                        || import_name.strip_prefix("[export]") == Some(ri.as_str())
                })
                .cloned()
                .collect();
            for (ri, rn) in &matching_resource_ifaces {
                // Remove the component's definer entry **only** for the
                // specific (interface, resource_name) pair matched here.
                //
                // Prior to the LS-A-17 fix this filter ignored the
                // interface (`|(idx, _iface, r)| ...`), so a component
                // that imported `[resource-drop]X` from interface `I_x`
                // AND defined its own resource `X` in unrelated
                // interface `I_y` lost the `(comp, I_y, X)` definer
                // entry too. Same-resource-name across different
                // interfaces is permitted by the Component Model.
                let keys_to_remove: Vec<_> = defines_cache
                    .keys()
                    .filter(|(idx, iface, r)| *idx == *from_comp && iface == ri && r == rn)
                    .cloned()
                    .collect();
                for key in keys_to_remove {
                    defines_cache.remove(&key);
                }
            }
        }

        // Derive `definer_cache` (#467). The definer of a resource is a
        // component that still DEFINES it after the re-exporter removal
        // above: one that does not itself import the resource's interface
        // (the terminal of the composition chain). Deriving it from the
        // surviving `defines_cache` makes the answer independent of the
        // order the passes visited candidates in; the previous
        // first/last-visited-wins choice could crown a component that the
        // removal step then discarded as a re-exporter, leaving NO definer
        // for a resource that had a perfectly good one.
        //
        // If more than one survivor remains (two components both terminal
        // for the same interface+resource, which a well-formed composition
        // does not produce) the LOWEST component index wins: component
        // indices are the input order the caller supplied, so the tie-break
        // is a function of the input, not of hashing.
        let mut definer_cache: HashMap<(String, String), Option<usize>> = candidate_resources
            .into_iter()
            .map(|key| (key, None))
            .collect();
        for (idx, iface, rn) in defines_cache.keys() {
            let slot = definer_cache
                .get_mut(&(iface.clone(), rn.clone()))
                .expect("every defines_cache key is a candidate resource");
            *slot = Some(slot.map_or(*idx, |cur| cur.min(*idx)));
        }

        ResourceGraph {
            graph,
            comp_nodes,
            resource_nodes,
            defines_cache,
            definer_cache,
        }
    }

    /// Does the given component define (own) the resource?
    /// A defining component has canonical ResourceRep entries.
    /// Tries both bare and `[export]`-prefixed interface name variants.
    pub fn defines_resource(&self, comp_idx: usize, interface: &str, resource_name: &str) -> bool {
        let rn = resource_name.to_string();
        // Try exact match first
        if let Some(&v) = self
            .defines_cache
            .get(&(comp_idx, interface.to_string(), rn.clone()))
        {
            return v;
        }
        // Try with [export] prefix added
        if let Some(&v) =
            self.defines_cache
                .get(&(comp_idx, format!("[export]{}", interface), rn.clone()))
        {
            return v;
        }
        // Try with [export] prefix stripped
        if let Some(stripped) = interface.strip_prefix("[export]")
            && let Some(&v) = self
                .defines_cache
                .get(&(comp_idx, stripped.to_string(), rn))
        {
            return v;
        }
        false
    }

    /// Which component defines the given resource? Returns None if unknown.
    /// Tries both bare and `[export]`-prefixed interface name variants.
    pub fn resource_definer(&self, interface: &str, resource_name: &str) -> Option<usize> {
        let rn = resource_name.to_string();
        if let Some(&v) = self.definer_cache.get(&(interface.to_string(), rn.clone())) {
            return v;
        }
        if let Some(&v) = self
            .definer_cache
            .get(&(format!("[export]{}", interface), rn.clone()))
        {
            return v;
        }
        if let Some(stripped) = interface.strip_prefix("[export]")
            && let Some(&v) = self.definer_cache.get(&(stripped.to_string(), rn))
        {
            return v;
        }
        None
    }

    /// Is the component a re-exporter for the resource?
    /// A re-exporter has ResourceNew but not ResourceRep.
    pub fn is_reexporter(&self, comp_idx: usize, interface: &str, resource_name: &str) -> bool {
        if let Some(&comp_node) = self.comp_nodes.get(&comp_idx) {
            let key = (interface.to_string(), resource_name.to_string());
            if let Some(&resource_node) = self.resource_nodes.get(&key) {
                return self
                    .graph
                    .edges_directed(resource_node, petgraph::Direction::Incoming)
                    .any(|e| {
                        e.source() == comp_node && matches!(e.weight(), GraphEdge::Reexports)
                    });
            }
        }
        false
    }

    /// Does the given component participate in handling this resource at all?
    pub fn uses_resource(&self, comp_idx: usize, interface: &str, resource_name: &str) -> bool {
        if let Some(&comp_node) = self.comp_nodes.get(&comp_idx) {
            let key = (interface.to_string(), resource_name.to_string());
            if let Some(&resource_node) = self.resource_nodes.get(&key) {
                return self
                    .graph
                    .edges_directed(resource_node, petgraph::Direction::Incoming)
                    .any(|e| e.source() == comp_node);
            }
        }
        false
    }

    /// Debug: dump the graph structure.
    pub fn dump(&self) {
        for node_idx in self.graph.node_indices() {
            let node = &self.graph[node_idx];
            let edges: Vec<_> = self
                .graph
                .edges_directed(node_idx, petgraph::Direction::Outgoing)
                .map(|e| format!("{:?} -> {:?}", e.weight(), self.graph[e.target()]))
                .collect();
            if !edges.is_empty() {
                eprintln!("  {:?}: {}", node, edges.join(", "));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::{CanonicalEntry, CoreModule, ImportKind, ModuleImport, ParsedComponent};

    fn empty_pc() -> ParsedComponent {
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

    fn empty_cm() -> CoreModule {
        CoreModule {
            index: 0,
            bytes: vec![],
            types: vec![],
            imports: vec![],
            exports: vec![],
            functions: vec![],
            memories: vec![],
            tables: vec![],
            globals: vec![],
            start: None,
            data_count: None,
            element_count: 0,
            custom_sections: vec![],
            code_section_range: None,
            global_section_range: None,
            element_section_range: None,
            data_section_range: None,
        }
    }

    fn imp(module: &str, name: &str) -> ModuleImport {
        ModuleImport {
            module: module.into(),
            name: name.into(),
            kind: ImportKind::Function(0),
        }
    }

    /// LS-A-17 F1 — definer purge ignores interface name.
    ///
    /// Component 0 imports a resource named "data" from `shared:lib/storage`.
    /// Component 1 ALSO has a resource named "data" — but in interface
    /// `ns:other/cache`, completely unrelated. Prior to the fix, the
    /// cleanup loop filtered the defines_cache by `(comp == 1) &&
    /// (resource_name == "data")` ignoring iface, purging component 1's
    /// legitimate definer entry for (ns:other/cache, data).
    #[test]
    fn ls_a_17_definer_survives_unrelated_import_with_same_resource_name() {
        let mut c0 = empty_pc();
        c0.canonical_functions
            .push(CanonicalEntry::ResourceRep { resource: 0 });
        let mut m0 = empty_cm();
        m0.imports
            .push(imp("shared:lib/storage", "[resource-rep]data"));
        c0.core_modules.push(m0);

        let mut c1 = empty_pc();
        c1.canonical_functions
            .push(CanonicalEntry::ResourceRep { resource: 0 });
        let mut m1 = empty_cm();
        m1.imports.push(imp("ns:other/cache", "[resource-rep]data"));
        c1.core_modules.push(m1);

        let mut resolved = HashMap::new();
        resolved.insert(
            (1usize, "shared:lib/storage".to_string()),
            (0usize, "shared:lib/storage".to_string()),
        );

        let rg = ResourceGraph::build(&resolved, &[c0, c1]);
        assert!(
            rg.defines_resource(1, "ns:other/cache", "data"),
            "comp 1's definer entry for ns:other/cache#data was purged \
             by an unrelated import that shares the resource name"
        );
        assert_eq!(rg.resource_definer("ns:other/cache", "data"), Some(1));
    }

    /// LS-A-17 / #295 — rep-backed `Defines` is AUTHORITATIVE over an
    /// export-inferred terminal exporter that holds no canonical `ResourceRep`.
    ///
    /// Comp 0 holds the rep for `svc:lib/api#thing` (`ResourceRep` +
    /// `[resource-rep]thing`). Comp 1 holds NO rep but is the export-resolution
    /// terminal for `svc:lib/api` (consumer comp 2 resolves to it) and does not
    /// import the resource — so the terminal-exporter pass treats it as a
    /// definer. Before the #295 hardening that pass ran `.insert(...)` before
    /// the rep-backed candidate merge (`.or_insert(...)`), so comp 1 silently
    /// OVERRODE comp 0: `resource_definer` returned `Some(1)` (the non-rep
    /// terminal) and `defines_resource(1, ..)` was `true`. The fix skips
    /// export-inferred attribution for any resource that already has a
    /// rep-backed candidate, so the rep holder (comp 0) is authoritative.
    ///
    /// (Reachability to a live misroute was REFUTED — the resolver consumes
    /// `resource_definer` only as `.is_some()` and routes via downgrade-only
    /// logic — so this guards robustness, not a reachable loss. See #295.)
    #[test]
    fn ls_a_17_rep_backed_definer_authoritative_over_export_terminal() {
        // Comp 0: the genuine rep holder for svc:lib/api#thing.
        let mut c0 = empty_pc();
        c0.canonical_functions
            .push(CanonicalEntry::ResourceRep { resource: 0 });
        let mut m0 = empty_cm();
        m0.imports.push(imp("svc:lib/api", "[resource-rep]thing"));
        c0.core_modules.push(m0);

        // Comp 1: no canonical entries, no resource imports — a bare export
        // terminal that holds no rep.
        let c1 = empty_pc();

        // Comp 2: a consumer that imports svc:lib/api, resolved to comp 1
        // (making comp 1 the terminal exporter the second pass would attribute).
        let c2 = empty_pc();

        let mut resolved = HashMap::new();
        resolved.insert(
            (2usize, "svc:lib/api".to_string()),
            (1usize, "svc:lib/api".to_string()),
        );

        let rg = ResourceGraph::build(&resolved, &[c0, c1, c2]);

        // Rep holder (comp 0) is the authoritative definer.
        assert_eq!(
            rg.resource_definer("svc:lib/api", "thing"),
            Some(0),
            "#295: rep-backed definer (comp 0) must win over the no-rep export \
             terminal (comp 1)"
        );
        assert!(
            rg.defines_resource(0, "svc:lib/api", "thing"),
            "#295: the rep holder must remain a definer"
        );
        // The no-rep export terminal must NOT be recorded as a definer.
        assert!(
            !rg.defines_resource(1, "svc:lib/api", "thing"),
            "#295: a no-rep export terminal must not override / shadow the rep \
             holder as definer"
        );
    }

    /// LS-A-17 / #295 (`[export]`-prefix variant): the rep-backed authority
    /// guard must be `[export]`-prefix-INSENSITIVE, matching the lookup
    /// semantics of `defines_resource`/`resource_definer` (which try bare and
    /// `[export]`-prefixed iface variants). Found by the mythos-auto discover
    /// pass on PR #296: the rep holder registers the resource under
    /// `svc:lib/api`, but the no-rep export terminal's resource node is keyed
    /// `[export]svc:lib/api` (a distinct `HashMap` key). An exact-key guard
    /// (`rep_backed_resources.contains(("[export]svc:lib/api", "thing"))`)
    /// returns false, so the no-rep terminal is still attributed and
    /// `defines_resource(1, "svc:lib/api", "thing")` wrongly returns true via
    /// the `[export]`-alias lookup. The guard must normalise the `[export]`
    /// prefix on both sides.
    #[test]
    fn ls_a_17_rep_backed_guard_is_export_prefix_insensitive() {
        // Comp 0: rep holder, registers under the BARE interface `svc:lib/api`.
        let mut c0 = empty_pc();
        c0.canonical_functions
            .push(CanonicalEntry::ResourceRep { resource: 0 });
        let mut m0 = empty_cm();
        m0.imports.push(imp("svc:lib/api", "[resource-rep]thing"));
        c0.core_modules.push(m0);

        // Comp 1: no-rep export terminal.
        let c1 = empty_pc();

        // Comp 2: pure consumer that drops `thing` under the `[export]`-prefixed
        // interface — this creates the distinct `("[export]svc:lib/api", thing)`
        // resource node — AND imports `svc:lib/api`, resolved to comp 1.
        let mut c2 = empty_pc();
        let mut m2 = empty_cm();
        m2.imports
            .push(imp("[export]svc:lib/api", "[resource-drop]thing"));
        c2.core_modules.push(m2);

        let mut resolved = HashMap::new();
        resolved.insert(
            (2usize, "svc:lib/api".to_string()),
            (1usize, "svc:lib/api".to_string()),
        );

        let rg = ResourceGraph::build(&resolved, &[c0, c1, c2]);

        // The no-rep export terminal (comp 1) must NOT be a definer even via the
        // `[export]`-alias lookup — the bare-keyed rep-backed candidate (comp 0)
        // is authoritative regardless of `[export]` prefixing.
        assert!(
            !rg.defines_resource(1, "svc:lib/api", "thing"),
            "#295/[export]: a no-rep export terminal must not be attributed as \
             definer when the rep holder registered under the bare interface \
             and the terminal's node is [export]-prefixed (guard must normalise \
             the [export] prefix)"
        );
        assert!(
            rg.defines_resource(0, "svc:lib/api", "thing"),
            "#295/[export]: the rep holder remains the definer"
        );
    }

    /// LS-A-17 F2 — terminal exporter pass uses an over-broad
    /// `to_also_imports_resource` check.
    ///
    /// Component 0 imports two unrelated resource interfaces:
    /// `svc:bridge/api` and `wasi:io/poll`. Component 1 is the definer
    /// of `svc:bridge/api#thing`. Prior to the fix, the terminal
    /// exporter pass marked comp 1 as NOT terminal because comp 0
    /// imported "any resource interface" — including the unrelated
    /// wasi:io/poll. The fix scopes the check to the specific iface
    /// being attributed.
    #[test]
    fn ls_a_17_terminal_definer_with_unrelated_resource_import() {
        let mut c0 = empty_pc();
        let mut m0 = empty_cm();
        m0.imports
            .push(imp("svc:bridge/api", "[resource-drop]thing"));
        m0.imports
            .push(imp("wasi:io/poll", "[resource-drop]pollable"));
        c0.core_modules.push(m0);

        // Comp 1 — terminal definer for svc:bridge/api#thing, but with
        // empty canonical_functions (post-flatten case).
        let c1 = empty_pc();

        let mut resolved = HashMap::new();
        resolved.insert(
            (0usize, "svc:bridge/api".to_string()),
            (1usize, "svc:bridge/api".to_string()),
        );
        // External host import — also produces a resource_node from
        // c0's [resource-drop] but should not affect comp 1's
        // attribution.
        resolved.insert(
            (0usize, "wasi:io/poll".to_string()),
            (usize::MAX, "wasi:io/poll".to_string()),
        );

        let rg = ResourceGraph::build(&resolved, &[c0, c1]);
        assert_eq!(
            rg.resource_definer("svc:bridge/api", "thing"),
            Some(1),
            "terminal-exporter pass mis-classified comp 1 as a re-exporter \
             because comp 0 imports an unrelated resource interface"
        );
    }

    /// LS-A-18 — [resource-drop] only handled when !has_any_canon.
    ///
    /// A re-exporter (has ResourceNew) that ALSO drops a foreign
    /// resource Y must register Y in the graph. Prior to the fix, the
    /// first pass stripped only [resource-rep] and [resource-new]; the
    /// second pass that handles [resource-drop] only ran when
    /// `!has_any_canon`, so a re-exporter dropping a foreign resource
    /// had its drop call invisible to the graph.
    #[test]
    fn ls_a_18_drop_on_foreign_resource_registers_node_for_reexporter() {
        let mut c0 = empty_pc();
        c0.canonical_functions
            .push(CanonicalEntry::ResourceNew { resource: 0 });
        let mut m = empty_cm();
        m.imports.push(imp("iface:a/x", "[resource-new]thingX"));
        m.imports.push(imp("iface:b/y", "[resource-drop]thingY"));
        c0.core_modules.push(m);

        let rg = ResourceGraph::build(&HashMap::new(), &[c0]);
        assert!(
            rg.uses_resource(0, "iface:b/y", "thingY"),
            "re-exporter that drops a foreign resource must register \
             a graph node for that resource (LS-A-18); otherwise the \
             merger routes the drop to the wrong handle table"
        );
    }

    /// #467 — two components qualify as definer; hash order must not pick.
    ///
    /// Comp 0 and comp 1 both hold a `ResourceRep` for `svc:lib/api#thing`
    /// (rep-backed candidates). Comp 1 ALSO imports `svc:lib/api` from comp 0,
    /// so it is a re-exporter and comp 0 is the terminal definer. The old
    /// code recorded whichever candidate its `HashMap` walk visited first and
    /// then discarded comp 1 as a re-exporter, so `resource_definer` answered
    /// `None` on roughly half of the builds. Each `build` draws fresh hash
    /// seeds, so repeating it exercises both orders.
    #[test]
    fn issue_467_definer_is_the_terminal_candidate_not_the_first_visited() {
        let make = || {
            let mut c = empty_pc();
            c.canonical_functions
                .push(CanonicalEntry::ResourceRep { resource: 0 });
            let mut m = empty_cm();
            m.imports.push(imp("svc:lib/api", "[resource-rep]thing"));
            c.core_modules.push(m);
            c
        };
        let comps = [make(), make()];
        let mut resolved = HashMap::new();
        resolved.insert(
            (1usize, "svc:lib/api".to_string()),
            (0usize, "svc:lib/api".to_string()),
        );
        for run in 0..200 {
            let rg = ResourceGraph::build(&resolved, &comps);
            assert_eq!(
                rg.resource_definer("svc:lib/api", "thing"),
                Some(0),
                "run {run}: the terminal exporter (comp 0) is the definer"
            );
            assert!(rg.defines_resource(0, "svc:lib/api", "thing"));
            assert!(!rg.defines_resource(1, "svc:lib/api", "thing"));
        }
    }

    /// #467 follow-up: two TERMINAL candidates (neither imports the other)
    /// both survive re-exporter removal; the lowest component index is the
    /// definer on every build, independent of hash order.
    #[test]
    fn issue_467_two_terminal_candidates_tie_break_to_the_lowest_index() {
        let make = || {
            let mut c = empty_pc();
            c.canonical_functions
                .push(CanonicalEntry::ResourceRep { resource: 0 });
            let mut m = empty_cm();
            m.imports.push(imp("svc:lib/api", "[resource-rep]thing"));
            c.core_modules.push(m);
            c
        };
        let comps = [make(), make()];
        let resolved = HashMap::new();
        for run in 0..200 {
            let rg = ResourceGraph::build(&resolved, &comps);
            assert_eq!(
                rg.resource_definer("svc:lib/api", "thing"),
                Some(0),
                "run {run}: the tie between two terminal candidates goes to the lowest index"
            );
            assert!(rg.defines_resource(0, "svc:lib/api", "thing"));
            assert!(rg.defines_resource(1, "svc:lib/api", "thing"));
        }
    }

    /// #467 follow-up: when EVERY candidate also imports the resource's
    /// interface, all are removed as re-exporters and the resource keeps an
    /// explicit absence of definer. This pins the behaviour the change
    /// preserved (the old code also ended at `None` here); it is coverage of
    /// the branch, not a regression test for #467.
    #[test]
    fn issue_467_all_candidates_reexporters_leaves_no_definer() {
        let make = || {
            let mut c = empty_pc();
            c.canonical_functions
                .push(CanonicalEntry::ResourceRep { resource: 0 });
            let mut m = empty_cm();
            m.imports.push(imp("svc:lib/api", "[resource-rep]thing"));
            c.core_modules.push(m);
            c
        };
        let comps = [make(), make()];
        let mut resolved = HashMap::new();
        resolved.insert(
            (0usize, "svc:lib/api".to_string()),
            (1usize, "svc:lib/api".to_string()),
        );
        resolved.insert(
            (1usize, "svc:lib/api".to_string()),
            (0usize, "svc:lib/api".to_string()),
        );
        for run in 0..50 {
            let rg = ResourceGraph::build(&resolved, &comps);
            assert_eq!(
                rg.resource_definer("svc:lib/api", "thing"),
                None,
                "run {run}: no candidate survives, so there is no definer"
            );
            assert!(!rg.defines_resource(0, "svc:lib/api", "thing"));
            assert!(!rg.defines_resource(1, "svc:lib/api", "thing"));
        }
    }
}
