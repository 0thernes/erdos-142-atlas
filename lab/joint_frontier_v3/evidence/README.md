# Evidence and its limits

Run `python verify_package.py` from the package root to recompute [SHA-256 digests](../SHA256SUMS) and [content SWHIDs](../SWHIDS.txt). These are local identifiers. Their calculation establishes no archival deposit. Comparing hashes requires an independently trusted reference copy.

The current [detached receipt](../SHA256SUMS.ots) concerns the exact bytes of the root SHA256SUMS file. An [OpenTimestamps](https://github.com/opentimestamps/opentimestamps-client) calendar receipt can be pending. No Bitcoin confirmation for edition 3 is claimed here. Run `ots upgrade SHA256SUMS.ots` and `ots verify SHA256SUMS.ots` on a copy with a validating Bitcoin node. Retain the original receipt separately.

## Previous commitments

Edition 1 matches [blockstream.info block 979755](https://blockstream.info/block/00000000000000000000519e886871b859ae87b9f8d03dcd4d31a6cbe0fdb4ed).

Edition 2 matches [blockstream.info block 979760](https://blockstream.info/block/0000000000000000000061ea4bcbdd5d64cd1822f835e772df19724be7fbeb87).

The v1 and v2 directories contain the original manifests, upgraded receipts and the 80-byte block headers returned by the named public explorers. Earlier packages remain unchanged. Run `python evidence/header_check.py` with the Python opentimestamps library installed. The check replays each timestamp against the manifest digest and tests the Merkle root, block hash and proof-of-work target against the saved header. The height and best-chain membership depend on the explorer data. No independent full-node validation is claimed.

A time commitment concerns the existence of bytes. It cannot certify authorship, originality, peer review, mathematical correctness or a person's signature. See [publication status](../deposit/STATUS.md).
