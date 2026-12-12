"""Small independent spot checks. The full replay still requires the witness."""
import check as c


def spot_check():
    bounds = c.corner_bounds()
    c.require(len(bounds) == 5, "strip count")
    c.require(c.log_bounds(c.F(2))[0] > c.F("0.6931471805599453"), "lower log")
    c.require(c.log_bounds(c.F(2))[1] < c.F("0.6931471805599454"), "upper log")
    points = {(0, 0), (c.N, c.M), (1, 127), (5, 107), (12345, 57)}
    for s in c.CUTS:
        i = int((s-c.S0)*c.N)
        points.update((k, j) for k in (i-1, i, i+1) if 0 <= k <= c.N
                      for j in (0, 63, c.M))
    for i, j in sorted(points):
        s, t = c.S0 + c.F(i, c.N), c.T0 + c.F(2*j, c.M)
        unit, cols = c.columns(i, True)
        exact = list(cols)[j]
        _, rounded = c.columns(i, False)
        inward = list(rounded)[j]
        for h, x in enumerate(c.endpoints(s, t)):
            pos = (x-c.S0)*c.N
            c.require(pos*unit == exact[h], "affine columns")
            move = (inward[h]-pos*c.Q)*(-1)**h
            c.require(0 <= move < 1, "rounding direction")
        c.require((s-c.T0)*c.M/2 == 56+c.F(i,512), "low child")
        c.require((-2*s-c.T0)*c.M/2 == 128-c.F(i,256), "high child")
    for size in (8*c.COUNT-1, 8*c.COUNT):
        class BadFile:
            st_size = size

            def stat(self):
                return self

            def read_bytes(self):
                return b"incorrect witness"

        try:
            c.read_witness(BadFile())
        except ValueError as exc:
            c.require(str(exc) == ("witness hash" if size == 8*c.COUNT else "wrong length"),
                      "input failure mode")
        else:
            raise ValueError("invalid witness accepted")
    print("PASS", len(points), "endpoint and child checks, log intervals and bad inputs")


if __name__ == "__main__":
    spot_check()
