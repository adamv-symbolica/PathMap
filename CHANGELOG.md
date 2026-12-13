# Changelog

## 0.5.0

- This release pairs with `pathmap-derive` 0.4.0 for the grounded zipper trait signatures.
- Read zippers, including ACT and composite readers, stay on existing paths. An exact descent reports failure without moving the focus. Prefix descent stops at the last existing byte.
- Opening a reader at an arbitrary path is fallible. A consuming map or write zipper conversion returns its source on failure. Forking a grounded reader returns a reader directly.
- Write zippers retain missing-path movement through the new ZipperFloating trait. The Floating adapter provides that movement for readers.

See the [grounded and floating zipper migration guide](pathmap-book/src/1.02.08_grounded_zippers.md) for examples.
