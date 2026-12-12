"""Extract CP20F2 part 3 and strengthen its proof-number boundary checks."""
from pathlib import Path
from hashlib import sha256
import sys

if len(sys.argv) != 3:
    raise SystemExit("usage: python extract.py verify_v023_phase_rust.rs guarded3.rs")
source = Path(sys.argv[1]).read_text(encoding="utf8")
digest = sha256(source.encode()).hexdigest()
if digest != "67190dd8d2ab2d83f7503a5d1cef2d0cedb885fe1a9b6fe91a3f83cc5f8a4104":
    raise SystemExit(f"unexpected source digest {digest}")
lines = source.split("\n")
program = "\n".join([
    lines[0],
    "// Adapted from Alexander Stephen Donahue’s verify_v023_phase_rust.rs, part 3.",
    "// One worker, 2^25 entries, explicit child disproof check and saturation guard.",
    *lines[16:21], *lines[737:],
]).split("fn main() {")[0]
program = program.replace("for _ in 0..4 {", "for _ in 0..1 {")
program = program.replace(
    "if sum_phi >= INF_PN { self.tt.store(c_m, c_b, turn_u8, INF_PN, 0); return; }",
    """assert!(nmoves > 0);
            if min_delta == INF_PN {
                assert_eq!(sum_phi, 0);
                self.tt.store(c_m, c_b, turn_u8, INF_PN, 0);
                return;
            }
            assert!(sum_phi < INF_PN, "finite proof-number sum saturated");"""
)
program += "fn main() { verify_mbf5_eq_32(); }\n"
data = program.encode()
if sha256(data).hexdigest() != "875ced0350441ab11f21b163f82364a358d677b31de19af972767a3889b38a86":
    raise SystemExit("guarded source mismatch")
Path(sys.argv[2]).write_bytes(data)
