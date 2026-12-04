SOURCE_DATE_EPOCH=0 meld fuse consumer.comp.wasm provider.comp.wasm --memory shared --pack-rebase --reproducible -o a.wasm > /dev/null
SOURCE_DATE_EPOCH=0 meld fuse consumer.comp.wasm provider.comp.wasm --memory shared --pack-rebase --reproducible -o b.wasm > /dev/null
cmp a.wasm b.wasm
