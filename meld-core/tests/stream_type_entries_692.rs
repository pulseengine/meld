//! meld#692 / #726: the `pulseengine:async-edges` section (v3) describes each
//! stream and future type a built-in names, so a runtime can size its copies
//! and later route `__p3_transfer` between the two ends of a fused stream.
//!
//! The fixtures are the #662 component: one `stream<u32>`, with `stream.new`
//! wired directly and `stream.write` through wit-component's shim (two
//! wit-component versions). Rewriting the element type gives the cases with
//! no entry (`bool` is normalised on lift, `string` points outside the
//! element), which still fuse (owner decision 2026-12-04 on #726), and the
//! untyped case.

use std::path::Path;

use meld_core::{Fuser, FuserConfig, MemoryStrategy};

fn fixture_text(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/issue_662")
        .join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("tracked fixture {name}: {e}"))
}

fn fuse(wat: &str) -> meld_core::Result<Vec<u8>> {
    let bytes = wat::parse_str(wat).expect("fixture parses");
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(&bytes)?;
    fuser.fuse()
}

/// The fixture with every `stream<u32>` (the top-level type and the two in the
/// export shim) changed to `stream<element>`; `None` = untyped.
fn with_element(name: &str, element: Option<&str>) -> String {
    let text = fixture_text(name);
    assert_eq!(text.matches("(stream u32)").count(), 3, "{name}");
    let ty = match element {
        Some(e) => format!("(stream {e})"),
        None => "(stream)".to_string(),
    };
    text.replace("(stream u32)", &ty)
}

/// A minimal reader of the v3 layout, written from the format posted on
/// meld#692 rather than from meld's writer.
struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn u8(&mut self) -> u8 {
        let b = self.0[0];
        self.0 = &self.0[1..];
        b
    }
    fn uleb(&mut self) -> u32 {
        let (mut v, mut shift) = (0u32, 0);
        loop {
            let b = self.u8();
            v |= u32::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return v;
            }
            shift += 7;
        }
    }
    fn name(&mut self) -> String {
        let n = self.uleb() as usize;
        let s = String::from_utf8(self.0[..n].to_vec()).expect("utf-8");
        self.0 = &self.0[n..];
        s
    }
}

#[derive(Debug, PartialEq)]
struct TypeEntry {
    kind: u8,
    component: u32,
    elem_size: u32,
    elem_align: u32,
    memory: Option<u32>,
    adapter: String,
    imports: Vec<(String, String)>,
}

fn type_entries(core: &[u8]) -> Vec<TypeEntry> {
    let Some(data) = wasmparser::Parser::new(0)
        .parse_all(core)
        .find_map(|p| match p.ok()? {
            wasmparser::Payload::CustomSection(c) if c.name() == "pulseengine:async-edges" => {
                Some(c.data().to_vec())
            }
            _ => None,
        })
    else {
        return Vec::new();
    };
    let mut r = Reader(&data);
    assert_eq!(r.uleb(), 3, "version");
    assert_eq!(r.uleb(), 0, "flags");
    r.uleb(); // max_edges
    r.uleb();
    r.uleb();
    r.uleb();
    assert_eq!(r.uleb(), 0, "edge_count: the fixture has no async edge");
    let n = r.uleb();
    let entries = (0..n)
        .map(|_| {
            let kind = r.u8();
            let component = r.uleb();
            let elem_size = r.uleb();
            let elem_align = r.uleb();
            let memory = match r.u8() {
                0 => None,
                1 => Some(r.uleb()),
                b => panic!("memory_present {b}"),
            };
            let adapter = r.name();
            let imports = (0..r.uleb()).map(|_| (r.name(), r.name())).collect();
            TypeEntry {
                kind,
                component,
                elem_size,
                elem_align,
                memory,
                adapter,
                imports,
            }
        })
        .collect();
    assert!(r.0.is_empty(), "trailing bytes: {:?}", r.0);
    entries
}

fn func_imports(core: &[u8]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for p in wasmparser::Parser::new(0).parse_all(core) {
        if let Ok(wasmparser::Payload::ImportSection(s)) = p {
            for i in s.into_imports() {
                let i = i.expect("import");
                if matches!(i.ty, wasmparser::TypeRef::Func(_)) {
                    out.push((i.module.to_string(), i.name.to_string()));
                }
            }
        }
    }
    out
}

const FIXTURES: [&str; 2] = [
    "stream_write_via_shim.wat",
    "stream_write_via_shim_wt1263.wat",
];

// rivet: verifies SWV-167
#[test]
fn a_typed_stream_gets_one_entry_naming_its_built_ins() {
    for name in FIXTURES {
        let fused = fuse(&fixture_text(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
        let entries = type_entries(&fused);
        assert_eq!(
            entries.len(),
            1,
            "{name}: one (component, type): {entries:?}"
        );
        let e = &entries[0];
        assert_eq!(
            (e.kind, e.component),
            (0, 0),
            "{name}: a stream of component 0"
        );
        assert_eq!((e.elem_size, e.elem_align), (4, 4), "{name}: u32");
        assert_eq!(e.memory, Some(0), "{name}: stream.write names the memory");
        assert_eq!(e.adapter, "", "{name}: v3 copies bytes as-is");
        let mut fields: Vec<&str> = e.imports.iter().map(|(_, f)| f.as_str()).collect();
        fields.sort_unstable();
        assert_eq!(
            fields,
            ["[async-lower][stream-write-0]get", "[stream-new-0]get"],
            "{name}"
        );
        let emitted = func_imports(&fused);
        for i in &e.imports {
            assert!(
                emitted.contains(i),
                "{name}: {i:?} is not an import of {emitted:?}"
            );
        }
    }
}

// rivet: verifies SWV-167
#[test]
fn an_untyped_stream_has_size_zero_and_align_one() {
    for name in FIXTURES {
        let fused = fuse(&with_element(name, None)).unwrap_or_else(|e| panic!("{name}: {e}"));
        let entries = type_entries(&fused);
        assert_eq!(entries.len(), 1, "{name}");
        assert_eq!(
            (entries[0].elem_size, entries[0].elem_align),
            (0, 1),
            "{name}"
        );
    }
}

/// A tuple element (`issue_692/`, the #662 component with its element
/// changed), resolved through its type index.
fn tuple_fixture(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/issue_692")
        .join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("tracked fixture {name}: {e}"))
}

// rivet: verifies SWV-167
#[test]
fn a_padding_free_tuple_element_is_described() {
    let fused = fuse(&tuple_fixture("stream_tuple_u16_u16_u32.wat")).expect("fuses");
    let entries = type_entries(&fused);
    assert_eq!(entries.len(), 1);
    assert_eq!((entries[0].elem_size, entries[0].elem_align), (8, 4));
}

// rivet: verifies SWV-167
#[test]
fn an_element_not_copyable_as_bytes_gets_no_entry_and_still_fuses() {
    for name in FIXTURES {
        for element in ["bool", "string"] {
            let fused = fuse(&with_element(name, Some(element)))
                .unwrap_or_else(|e| panic!("{name}: stream<{element}> fused before v3: {e}"));
            assert_eq!(type_entries(&fused), vec![], "{name}: stream<{element}>");
        }
    }
    // u8 then u32 leaves three bytes of padding.
    let fused = fuse(&tuple_fixture("stream_tuple_u8_u32.wat")).expect("padded tuple fuses");
    assert_eq!(type_entries(&fused), vec![]);
}
