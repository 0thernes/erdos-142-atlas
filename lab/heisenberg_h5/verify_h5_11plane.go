// SPDX-License-Identifier: Apache-2.0
// Independent Go verifier for m_3(AG(3,5)) = alpha_4(H_5) = 42 (11-plane orbits).
// Zero shared code with h5_exact.rs: independently constructs AG(2,5) lines,
// AGL(2,5) stabilizers, shear canonicalization, and oblique-line branch-and-bound.
// Usage: go run verify_h5_11plane.go <target:44|43|42>
package main

import (
	"fmt"
	"math/bits"
	"os"
	"runtime"
	"sort"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
)

func idx2(x, y int) int { return 5*x + y }

type planeGeom struct {
	linesThrough [25][6]uint32
}

func newPlaneGeom() *planeGeom {
	lineSet := map[uint32]struct{}{}
	for x := 0; x < 5; x++ {
		for y := 0; y < 5; y++ {
			for u := 0; u < 5; u++ {
				for v := 0; v < 5; v++ {
					if u == 0 && v == 0 {
						continue
					}
					var m uint32
					for j := 0; j < 5; j++ {
						m |= 1 << uint(idx2((x+j*u)%5, (y+j*v)%5))
					}
					lineSet[m] = struct{}{}
				}
			}
		}
	}
	if len(lineSet) != 30 {
		panic("expected 30 lines in AG(2,5)")
	}
	pg := &planeGeom{}
	for i := 0; i < 25; i++ {
		c := 0
		for m := range lineSet {
			if (m>>uint(i))&1 != 0 {
				pg.linesThrough[i][c] = m ^ (1 << uint(i))
				c++
			}
		}
		if c != 6 {
			panic("expected 6 lines per point")
		}
	}
	return pg
}

func (pg *planeGeom) genCaps(minSz, maxSz int) [][]uint32 {
	out := make([][]uint32, maxSz+1)
	var dfs func(sel, avail uint32, sz int)
	dfs = func(sel, avail uint32, sz int) {
		if sz >= minSz {
			out[sz] = append(out[sz], sel)
		}
		if sz == maxSz {
			return
		}
		for avail != 0 {
			if sz+bits.OnesCount32(avail) < minSz {
				return
			}
			bit := avail & -avail
			avail ^= bit
			idx := bits.TrailingZeros32(bit)
			nxt := avail
			for _, oth := range pg.linesThrough[idx] {
				if bits.OnesCount32(sel&oth) == 2 {
					nxt &^= oth
				}
			}
			dfs(sel|bit, nxt, sz+1)
		}
	}
	dfs(0, (1<<25)-1, 0)
	return out
}

func stabAGL25(mask0 uint32) [][25]uint8 {
	var stab [][25]uint8
	for a := 0; a < 5; a++ {
		for b := 0; b < 5; b++ {
			for c := 0; c < 5; c++ {
				for d := 0; d < 5; d++ {
					if (a*d+25-b*c)%5 == 0 {
						continue
					}
					for s := 0; s < 5; s++ {
						for t := 0; t < 5; t++ {
							var img uint32
							var perm [25]uint8
							for x := 0; x < 5; x++ {
								for y := 0; y < 5; y++ {
									nx := (a*x + b*y + s) % 5
									ny := (c*x + d*y + t) % 5
									p := idx2(x, y)
									np := idx2(nx, ny)
									perm[p] = uint8(np)
									if (mask0>>uint(p))&1 != 0 {
										img |= 1 << uint(np)
									}
								}
							}
							if img == mask0 {
								stab = append(stab, perm)
							}
						}
					}
				}
			}
		}
	}
	return stab
}

func canonB1(caps []uint32, stab [][25]uint8) []uint32 {
	var trans [25][25]uint8
	for a := 0; a < 5; a++ {
		for b := 0; b < 5; b++ {
			ti := 5*a + b
			for x := 0; x < 5; x++ {
				for y := 0; y < 5; y++ {
					trans[ti][idx2(x, y)] = uint8(idx2((x+a)%5, (y+b)%5))
				}
			}
		}
	}
	seen := make(map[uint32]struct{}, len(caps))
	var reps []uint32
	for _, m := range caps {
		if _, ok := seen[m]; ok {
			continue
		}
		minM := m
		for _, perm := range stab {
			var pm uint32
			for tmp := m; tmp != 0; tmp &= tmp - 1 {
				pm |= 1 << perm[bits.TrailingZeros32(tmp)]
			}
			for ti := 0; ti < 25; ti++ {
				var tpm uint32
				for t2 := pm; t2 != 0; t2 &= t2 - 1 {
					tpm |= 1 << trans[ti][bits.TrailingZeros32(t2)]
				}
				seen[tpm] = struct{}{}
				if tpm < minM {
					minM = tpm
				}
			}
		}
		reps = append(reps, minM)
	}
	sort.Slice(reps, func(i, j int) bool { return reps[i] < reps[j] })
	return reps
}

type solver struct {
	pg      *planeGeom
	f2on3   [25]uint32
	f2on4   [25]uint32
	f3on4   [25]uint32
	f23on4  [25][25]uint32
	w1      int
	need    int
	nodes   uint64
}

func (s *solver) findPlaneCap(avail uint32, target int) (uint32, bool) {
	var rec func(sel, av uint32, sz int) (uint32, bool)
	rec = func(sel, av uint32, sz int) (uint32, bool) {
		if sz == target {
			return sel, true
		}
		for av != 0 {
			if sz+bits.OnesCount32(av) < target {
				return 0, false
			}
			bit := av & -av
			av ^= bit
			idx := bits.TrailingZeros32(bit)
			nav := av
			for _, oth := range s.pg.linesThrough[idx] {
				if bits.OnesCount32(sel&oth) == 2 {
					nav &^= oth
				}
			}
			if ans, ok := rec(sel|bit, nav, sz+1); ok {
				return ans, true
			}
		}
		return 0, false
	}
	return rec(0, avail, 0)
}

func (s *solver) dfs3(b2, sel3, av3, av4 uint32, sz3, need34 int) (uint32, uint32, bool) {
	s.nodes++
	maxRem4 := bits.OnesCount32(av4)
	if maxRem4 > s.w1 {
		maxRem4 = s.w1
	}
	if sz3+maxRem4 >= need34 {
		need4 := need34 - sz3
		if need4 <= 0 {
			return sel3, 0, true
		}
		if b4, ok := s.findPlaneCap(av4, need4); ok {
			return sel3, b4, true
		}
	}
	if sz3 == s.w1 {
		return 0, 0, false
	}
	for av3 != 0 {
		rem3 := bits.OnesCount32(av3)
		if rem3 > s.w1-sz3 {
			rem3 = s.w1 - sz3
		}
		if sz3+rem3+maxRem4 < need34 {
			return 0, 0, false
		}
		bit := av3 & -av3
		av3 ^= bit
		p3 := bits.TrailingZeros32(bit)
		nav4 := av4 &^ s.f3on4[p3]
		for m2 := b2; m2 != 0; m2 &= m2 - 1 {
			nav4 &^= s.f23on4[bits.TrailingZeros32(m2)][p3]
		}
		nmax4 := bits.OnesCount32(nav4)
		if nmax4 > s.w1 {
			nmax4 = s.w1
		}
		nrem3 := bits.OnesCount32(av3)
		if nrem3 > s.w1-sz3-1 {
			nrem3 = s.w1 - sz3 - 1
		}
		if sz3+1+nrem3+nmax4 < need34 {
			continue
		}
		nav3 := av3
		for _, oth := range s.pg.linesThrough[p3] {
			if bits.OnesCount32(sel3&oth) == 2 {
				nav3 &^= oth
			}
		}
		if b3, b4, ok := s.dfs3(b2, sel3|bit, nav3, nav4, sz3+1, need34); ok {
			return b3, b4, true
		}
	}
	return 0, 0, false
}

func (s *solver) dfs2(sel2, av2, av3, av4 uint32, sz2 int) (uint32, uint32, uint32, bool) {
	s.nodes++
	max3 := bits.OnesCount32(av3)
	if max3 > s.w1 {
		max3 = s.w1
	}
	max4 := bits.OnesCount32(av4)
	if max4 > s.w1 {
		max4 = s.w1
	}
	if sz2+max3+max4 >= s.need && sz2+2*s.w1 >= s.need {
		need34 := s.need - sz2
		if need34 < 0 {
			need34 = 0
		}
		if b3, b4, ok := s.dfs3(sel2, 0, av3, av4, 0, need34); ok {
			return sel2, b3, b4, true
		}
	}
	if sz2 == s.w1 {
		return 0, 0, 0, false
	}
	for av2 != 0 {
		rem2 := bits.OnesCount32(av2)
		if rem2 > s.w1-sz2 {
			rem2 = s.w1 - sz2
		}
		if sz2+rem2+max3+max4 < s.need {
			return 0, 0, 0, false
		}
		bit := av2 & -av2
		av2 ^= bit
		p2 := bits.TrailingZeros32(bit)
		nav3 := av3 &^ s.f2on3[p2]
		nav4 := av4 &^ s.f2on4[p2]
		nmax3 := bits.OnesCount32(nav3)
		if nmax3 > s.w1 {
			nmax3 = s.w1
		}
		nmax4 := bits.OnesCount32(nav4)
		if nmax4 > s.w1 {
			nmax4 = s.w1
		}
		nrem2 := bits.OnesCount32(av2)
		if nrem2 > s.w1-sz2-1 {
			nrem2 = s.w1 - sz2 - 1
		}
		if sz2+1+nrem2+nmax3+nmax4 < s.need {
			continue
		}
		nav2 := av2
		for _, oth := range s.pg.linesThrough[p2] {
			if bits.OnesCount32(sel2&oth) == 2 {
				nav2 &^= oth
			}
		}
		if b2, b3, b4, ok := s.dfs2(sel2|bit, nav2, nav3, nav4, sz2+1); ok {
			return b2, b3, b4, true
		}
	}
	return 0, 0, 0, false
}

func main() {
	target := 44
	if len(os.Args) >= 2 {
		v, err := strconv.Atoi(os.Args[1])
		if err != nil {
			panic(err)
		}
		target = v
	}
	t0 := time.Now()
	pg := newPlaneGeom()
	var ob [25][25][3]uint8
	for p0 := 0; p0 < 25; p0++ {
		x0, y0 := p0/5, p0%5
		for p1 := 0; p1 < 25; p1++ {
			x1, y1 := p1/5, p1%5
			dx, dy := (x1+5-x0)%5, (y1+5-y0)%5
			ob[p0][p1] = [3]uint8{
				uint8(idx2((x0+2*dx)%5, (y0+2*dy)%5)),
				uint8(idx2((x0+3*dx)%5, (y0+3*dy)%5)),
				uint8(idx2((x0+4*dx)%5, (y0+4*dy)%5)),
			}
		}
	}
	minW1 := (target - 11 + 3) / 4
	caps := pg.genCaps(minW1, 11)
	orbits := []struct {
		name string
		mask uint32
	}{{"orb1_106197", 106197}, {"orb2_110485", 110485}}
	threads := 16
	if threads > runtime.NumCPU() {
		threads = runtime.NumCPU()
	}

	var grandNodes uint64
	for _, orb := range orbits {
		stab := stabAGL25(orb.mask)
		for w1 := 11; w1 >= minW1; w1-- {
			need := target - 11 - w1
			reps := canonB1(caps[w1], stab)
			tw := time.Now()
			var nextIdx atomic.Int64
			var found atomic.Bool
			var nodes atomic.Uint64
			var witMu sync.Mutex
			var wit [4]uint32
			var wg sync.WaitGroup
			for tid := 0; tid < threads; tid++ {
				wg.Add(1)
				go func() {
					defer wg.Done()
					var ln uint64
					for !found.Load() {
						i := int(nextIdx.Add(1) - 1)
						if i >= len(reps) {
							break
						}
						b1 := reps[i]
						s := &solver{pg: pg, w1: w1, need: need}
						for p0 := 0; p0 < 25; p0++ {
							in0 := (orb.mask >> uint(p0)) & 1
							for p1 := 0; p1 < 25; p1++ {
								c01 := in0 + ((b1 >> uint(p1)) & 1)
								if c01 == 0 {
									continue
								}
								p2, p3, p4 := ob[p0][p1][0], ob[p0][p1][1], ob[p0][p1][2]
								if c01 == 2 {
									s.f2on3[p2] |= 1 << p3
									s.f2on4[p2] |= 1 << p4
									s.f3on4[p3] |= 1 << p4
								} else {
									s.f23on4[p2][p3] = 1 << p4
								}
							}
						}
						if b2, b3, b4, ok := s.dfs2(0, (1<<25)-1, (1<<25)-1, (1<<25)-1, 0); ok {
							if !found.Swap(true) {
								witMu.Lock()
								wit = [4]uint32{b1, b2, b3, b4}
								witMu.Unlock()
							}
						}
						ln += s.nodes
					}
					nodes.Add(ln)
				}()
			}
			wg.Wait()
			grandNodes += nodes.Load()
			if found.Load() {
				fmt.Printf("GO_SAT target=%d %s w1=%d planes=(%d,%d,%d,%d,%d) nodes=%d time=%.2fs\n",
					target, orb.name, w1, orb.mask, wit[0], wit[1], wit[2], wit[3], nodes.Load(), time.Since(tw).Seconds())
				return
			}
			fmt.Printf("GO_UNSAT %s w1=%d need=%d reps=%d nodes=%d time=%.2fs\n",
				orb.name, w1, need, len(reps), nodes.Load(), time.Since(tw).Seconds())
		}
	}
	fmt.Printf("GO_COMPLETE_UNSAT_11PLANE target=%d total_nodes=%d time=%.2fs\n",
		target, grandNodes, time.Since(t0).Seconds())
}
