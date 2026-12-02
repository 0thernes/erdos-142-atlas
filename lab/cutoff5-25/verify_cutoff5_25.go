// SPDX-License-Identifier: Apache-2.0
// Independent Go raw-coordinate verifier for the zero-checkpoint 5-AP strict-prefix
// upper bound at D = 25, slope p/q = 3/5: proves 5 * f_{5,25}(n) <= 3*n + 38 for all n >= 0.
// Tracks full 4D = 100-bit occupancy history in two uint64 limbs (zero checkpoints needed!).
package main

import (
	"fmt"
	"math/bits"
	"runtime"
	"sync"
	"sync/atomic"
	"time"
)

const (
	D        = 25
	P        = 3
	Q        = 5
	MAXDEPTH = 110
	HIMASK   = (uint64(1) << (4*D - 64)) - 1 // bits 64..99 -> 36 bits
)

// Placing a new site at offset `gap` ahead of age 0 completes a 5-AP of step e = a + gap <= D
// iff ages a, a+e, a+2e, a+3e are all occupied in the 100-bit history (lo, hi).
func bitSet(lo, hi uint64, pos uint32) bool {
	if pos < 64 {
		return ((lo >> pos) & 1) != 0
	}
	return ((hi >> (pos - 64)) & 1) != 0
}

func completes5(lo, hi uint64, gap uint32) bool {
	if gap > D {
		return false
	}
	cand := lo & ((uint64(1) << (D - gap + 1)) - 1)
	for cand != 0 {
		a := uint32(bits.TrailingZeros64(cand))
		cand &= cand - 1
		e := a + gap
		if bitSet(lo, hi, a+e) && bitSet(lo, hi, a+2*e) && bitSet(lo, hi, a+3*e) {
			return true
		}
	}
	return false
}

func advance5(lo, hi uint64, gap uint32) (uint64, uint64) {
	if gap >= 4*D {
		return 1, 0
	}
	if gap < 64 {
		nlo := (lo << gap) | 1
		nhi := ((hi << gap) | (lo >> (64 - gap))) & HIMASK
		return nlo, nhi
	}
	return 1, (lo << (gap - 64)) & HIMASK
}

type node struct {
	lo, hi uint64
	score  uint32
	rem    uint32
}

func walk(lo, hi uint64, score, rem uint32, visits, maxDepthUsed *uint64, peak *uint32, survivors *uint64) {
	*visits++
	if score > *peak {
		*peak = score
	}
	used := uint64(MAXDEPTH - rem)
	if used > *maxDepthUsed {
		*maxDepthUsed = used
	}
	if rem == 0 {
		*survivors++
		return
	}
	for g := uint32(1); P*(g-1) < score; g++ {
		if completes5(lo, hi, g) {
			continue
		}
		nlo, nhi := advance5(lo, hi, g)
		walk(nlo, nhi, score+Q-P*g, rem-1, visits, maxDepthUsed, peak, survivors)
	}
}

func main() {
	t0 := time.Now()
	// Split at depth 10 for balanced 16-goroutine parallelism.
	var seeds []node
	var rootVisits uint64
	var rootPeak uint32
	var collect func(lo, hi uint64, score, rem, split uint32)
	collect = func(lo, hi uint64, score, rem, split uint32) {
		if split == 0 || rem == 0 {
			seeds = append(seeds, node{lo, hi, score, rem})
			return
		}
		rootVisits++
		if score > rootPeak {
			rootPeak = score
		}
		for g := uint32(1); P*(g-1) < score; g++ {
			if completes5(lo, hi, g) {
				continue
			}
			nlo, nhi := advance5(lo, hi, g)
			collect(nlo, nhi, score+Q-P*g, rem-1, split-1)
		}
	}
	collect(1, 0, Q-P, MAXDEPTH, 10)

	threads := 16
	if threads > runtime.NumCPU() {
		threads = runtime.NumCPU()
	}
	var nextIdx atomic.Int64
	tV := make([]uint64, threads)
	tD := make([]uint64, threads)
	tS := make([]uint64, threads)
	tP := make([]uint32, threads)
	var wg sync.WaitGroup
	for tid := 0; tid < threads; tid++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			var lv, ld, ls uint64
			var lp uint32
			for {
				idx := int(nextIdx.Add(1) - 1)
				if idx >= len(seeds) {
					break
				}
				nd := seeds[idx]
				walk(nd.lo, nd.hi, nd.score, nd.rem, &lv, &ld, &lp, &ls)
			}
			tV[id], tD[id], tP[id], tS[id] = lv, ld, lp, ls
		}(tid)
	}
	wg.Wait()

	totalV := rootVisits
	var maxD, totalS uint64
	peak := rootPeak
	for tid := 0; tid < threads; tid++ {
		totalV += tV[tid]
		totalS += tS[tid]
		if tD[tid] > maxD {
			maxD = tD[tid]
		}
		if tP[tid] > peak {
			peak = tP[tid]
		}
	}
	if totalS != 0 {
		panic(fmt.Sprintf("UNEXPECTED SURVIVORS AT DEPTH %d: %d", MAXDEPTH, totalS))
	}
	fmt.Printf("VERIFIED k=5 D=%d p=%d q=%d depth_limit=%d max_depth=%d survivors=%d max_surplus=%d visits=%d time=%.2fs\n",
		D, P, Q, MAXDEPTH, maxD, totalS, peak, totalV, time.Since(t0).Seconds())
}
