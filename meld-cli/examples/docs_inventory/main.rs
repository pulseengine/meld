//! Writes `docs-inventory.json` to standard output, for the release assets:
//! `cargo run -p meld-cli --example docs_inventory > docs-inventory.json`.
//! The version is meld-cli's own, so the inventory names the release it
//! ships in.

mod inventory;

fn main() {
    let docs = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs");
    match inventory::inventory(&docs, env!("CARGO_PKG_VERSION")) {
        Ok(doc) => println!(
            "{}",
            serde_json::to_string_pretty(&doc).expect("JSON serialises")
        ),
        Err(e) => {
            eprintln!("docs_inventory: {e}");
            std::process::exit(1);
        }
    }
}
