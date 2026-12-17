"""Offline cross-check of upgraded prior OTS proofs against a saved public header.
Requires opentimestamps. This does not validate membership in Bitcoin's best chain.
"""
import hashlib, json
from pathlib import Path
from opentimestamps.core.serialize import BytesDeserializationContext
from opentimestamps.core.timestamp import DetachedTimestampFile
from opentimestamps.core.notary import BitcoinBlockHeaderAttestation

def require(ok):
    if not ok:
        raise ValueError("Header or timestamp mismatch")

for p in sorted(Path(__file__).resolve().parent.glob("v*/SHA256SUMS")):
    ts=DetachedTimestampFile.deserialize(BytesDeserializationContext(
        p.with_suffix('.ots').read_bytes()))
    require(hashlib.sha256(p.read_bytes()).digest()==ts.file_digest)
    headers=json.loads((p.parent/'header.json').read_text())
    require(len(headers)>0)
    for entry in headers:
        raw=bytes.fromhex(entry['header'])
        require(len(raw)==80)
        digest=hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()
        require(digest==entry['block'])
        require(raw[36:68][::-1].hex()==entry['merkle_root'])
        bits=int.from_bytes(raw[72:76],'little')
        require(3 <= bits>>24 <= 32 and 0 < bits&0xffffff < 0x800000)
        require(int(digest,16)<=(bits&0x7fffff)<<(8*((bits>>24)-3)))
        require(any(isinstance(a,BitcoinBlockHeaderAttestation)
                    and a.height==entry['height'] and m==raw[36:68]
                    for m,a in ts.timestamp.all_attestations()))
        print(p.parent.name,entry['height'],digest,entry['source'],'matched')
