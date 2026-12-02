// SPDX-License-Identifier: Apache-2.0
// Independent Go coordinate verifier for AP4BLOCK certificates (1 <= D <= 31).
// Tracks full 3D-bit occupancy history in two uint64 limbs (128 bits) and tests
// every potential 4-AP directly from raw site ages (zero shared code with Rust/C++/Lean).
package main

import (
	"encoding/binary"
	"fmt"
	"math/bits"
	"os"
	"runtime"
	"sort"
	"sync"
	"sync/atomic"
)

type row struct {
	occupied  uint64
	forbidden uint32
	label     uint32
}

type verifier struct {
	d, p, q, initial, stride, cap uint32
	recentMask                    uint64
	hiMask                        uint64
	rows                          []row
}

func (v *verifier) completes(lo, hi uint64, gap uint32) bool {
	if gap > v.d {
		return false
	}
	cand := lo & ((uint64(1) << (v.d - gap + 1)) - 1)
	for cand != 0 {
		a := uint32(bits.TrailingZeros64(cand))
		cand &= cand - 1
		e := a + gap
		second := a + e
		third := a + 2*e
		var b2, b3 uint64
		if second < 64 {
			b2 = (lo >> second) & 1
		} else {
			b2 = (hi >> (second - 64)) & 1
		}
		if b2 == 0 {
			continue
		}
		if third < 64 {
			b3 = (lo >> third) & 1
		} else {
			b3 = (hi >> (third - 64)) & 1
		}
		if b3 != 0 {
			return true
		}
	}
	return false
}

func (v *verifier) lookup(occ uint64, forbid uint32) (uint32, bool) {
	idx := sort.Search(len(v.rows), func(i int) bool {
		r := v.rows[i]
		if r.occupied != occ {
			return r.occupied > occ
		}
		return r.forbidden >= forbid
	})
	if idx < len(v.rows) && v.rows[idx].occupied == occ && v.rows[idx].forbidden == forbid {
		return v.rows[idx].label, true
	}
	return 0, false
}

func (v *verifier) checkNode(lo, hi uint64, inherited, value, remaining uint32, visits, leaves *uint64, maxSeen *uint32) error {
	*visits++
	if value > v.cap {
		return fmt.Errorf("interior score %d exceeds cap %d", value, v.cap)
	}
	if value > *maxSeen {
		*maxSeen = value
	}
	if remaining == 0 {
		*leaves++
		forbid := inherited
		for t := uint32(1); t <= v.d; t++ {
			if v.completes(lo, hi, t) {
				forbid |= uint32(1) << (t - 1)
			}
		}
		occ := lo & v.recentMask
		lbl, ok := v.lookup(occ, forbid)
		if !ok || lbl < value {
			return fmt.Errorf("missing or underlabelled checkpoint occ=%x forbid=%x need=%d got=%d ok=%v", occ, forbid, value, lbl, ok)
		}
		return nil
	}
	for g := uint32(1); v.p*(g-1) < value; g++ {
		if g <= v.d && ((inherited>>(g-1))&1) != 0 {
			continue
		}
		if v.completes(lo, hi, g) {
			continue
		}
		var nlo, nhi uint64
		if g >= 3*v.d {
			nlo, nhi = 1, 0
		} else if g < 64 {
			nlo = (lo << g) | 1
			nhi = ((hi << g) | (lo >> (64 - g))) & v.hiMask
		} else {
			nlo = 1
			nhi = (lo << (g - 64)) & v.hiMask
		}
		var ninh uint32
		if g < v.d {
			ninh = inherited >> g
		}
		if err := v.checkNode(nlo, nhi, ninh, value+v.q-v.p*g, remaining-1, visits, leaves, maxSeen); err != nil {
			return err
		}
	}
	return nil
}

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: verify_cutoff27 cert.ap4")
		os.Exit(2)
	}
	data, err := os.ReadFile(os.Args[1])
	if err != nil {
		fmt.Fprintf(os.Stderr, "FAIL: %v\n", err)
		os.Exit(1)
	}
	if len(data) < 36 || string(data[:8]) != "AP4BLOCK" {
		fmt.Fprintln(os.Stderr, "FAIL: bad AP4BLOCK header")
		os.Exit(1)
	}
	v := &verifier{
		d:       binary.LittleEndian.Uint32(data[8:12]),
		p:       binary.LittleEndian.Uint32(data[12:16]),
		q:       binary.LittleEndian.Uint32(data[16:20]),
		initial: binary.LittleEndian.Uint32(data[20:24]),
		stride:  binary.LittleEndian.Uint32(data[24:28]),
		cap:     binary.LittleEndian.Uint32(data[28:32]),
	}
	n := int(binary.LittleEndian.Uint32(data[32:36]))
	if v.d < 1 || v.d > 31 || v.p < 1 || v.p >= v.q || v.q > 10000 ||
		v.initial > 128 || v.stride < 1 || v.stride > 64 || v.cap < v.q-v.p ||
		len(data) != 36+16*n {
		fmt.Fprintln(os.Stderr, "FAIL: invalid header parameters or file length")
		os.Exit(1)
	}
	v.recentMask = (uint64(1) << (2 * v.d)) - 1
	if 3*v.d > 64 {
		v.hiMask = (uint64(1) << (3*v.d - 64)) - 1
	}
	v.rows = make([]row, n)
	for i := 0; i < n; i++ {
		off := 36 + 16*i
		r := row{
			occupied:  binary.LittleEndian.Uint64(data[off : off+8]),
			forbidden: binary.LittleEndian.Uint32(data[off+8 : off+12]),
			label:     binary.LittleEndian.Uint32(data[off+12 : off+16]),
		}
		if (r.occupied&1) == 0 || r.occupied > v.recentMask || r.forbidden >= (uint32(1)<<v.d) ||
			r.label < 1 || r.label > v.cap {
			fmt.Fprintf(os.Stderr, "FAIL: invalid checkpoint row %d\n", i)
			os.Exit(1)
		}
		v.rows[i] = r
	}
	sort.Slice(v.rows, func(i, j int) bool {
		if v.rows[i].occupied != v.rows[j].occupied {
			return v.rows[i].occupied < v.rows[j].occupied
		}
		return v.rows[i].forbidden < v.rows[j].forbidden
	})
	for i := 1; i < n; i++ {
		if v.rows[i-1].occupied == v.rows[i].occupied && v.rows[i-1].forbidden == v.rows[i].forbidden {
			fmt.Fprintln(os.Stderr, "FAIL: duplicate checkpoint")
			os.Exit(1)
		}
	}

	type task struct {
		lo, hi             uint64
		inherited, val, rem uint32
	}
	var rootTasks []task
	var totalV, totalL uint64
	var globalMax uint32
	var collectRoot func(lo, hi uint64, inherited, value, remaining, split uint32) error
	collectRoot = func(lo, hi uint64, inherited, value, remaining, split uint32) error {
		if split == 0 || remaining == 0 {
			rootTasks = append(rootTasks, task{lo, hi, inherited, value, remaining})
			return nil
		}
		totalV++
		if value > v.cap {
			return fmt.Errorf("interior score %d exceeds cap %d", value, v.cap)
		}
		if value > globalMax {
			globalMax = value
		}
		for g := uint32(1); v.p*(g-1) < value; g++ {
			if g <= v.d && ((inherited>>(g-1))&1) != 0 {
				continue
			}
			if v.completes(lo, hi, g) {
				continue
			}
			var nlo, nhi uint64
			if g >= 3*v.d {
				nlo, nhi = 1, 0
			} else if g < 64 {
				nlo = (lo << g) | 1
				nhi = ((hi << g) | (lo >> (64 - g))) & v.hiMask
			} else {
				nlo = 1
				nhi = (lo << (g - 64)) & v.hiMask
			}
			var ninh uint32
			if g < v.d {
				ninh = inherited >> g
			}
			if err := collectRoot(nlo, nhi, ninh, value+v.q-v.p*g, remaining-1, split-1); err != nil {
				return err
			}
		}
		return nil
	}
	split := uint32(6)
	if v.initial < split {
		split = v.initial
	}
	if err := collectRoot(1, 0, 0, v.q-v.p, v.initial, split); err != nil {
		fmt.Fprintf(os.Stderr, "FAIL root split: %v\n", err)
		os.Exit(1)
	}
	allTasks := make([]task, 0, len(rootTasks)+n)
	allTasks = append(allTasks, rootTasks...)
	for _, r := range v.rows {
		allTasks = append(allTasks, task{r.occupied, 0, r.forbidden, r.label, v.stride})
	}

	threads := 16
	if threads > runtime.NumCPU() {
		threads = runtime.NumCPU()
	}
	var nextIdx atomic.Int64
	var failed atomic.Bool
	var errMu sync.Mutex
	var firstErr error
	tV := make([]uint64, threads)
	tL := make([]uint64, threads)
	tM := make([]uint32, threads)
	var wg sync.WaitGroup
	for tid := 0; tid < threads; tid++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			var lv, ll uint64
			var lm uint32
			for !failed.Load() {
				idx := int(nextIdx.Add(1) - 1)
				if idx >= len(allTasks) {
					break
				}
				tk := allTasks[idx]
				if err := v.checkNode(tk.lo, tk.hi, tk.inherited, tk.val, tk.rem, &lv, &ll, &lm); err != nil {
					if !failed.Swap(true) {
						errMu.Lock()
						firstErr = err
						errMu.Unlock()
					}
					break
				}
			}
			tV[id], tL[id], tM[id] = lv, ll, lm
		}(tid)
	}
	wg.Wait()
	if failed.Load() {
		fmt.Fprintf(os.Stderr, "FAIL: %v\n", firstErr)
		os.Exit(1)
	}
	for tid := 0; tid < threads; tid++ {
		totalV += tV[tid]
		totalL += tL[tid]
		if tM[tid] > globalMax {
			globalMax = tM[tid]
		}
	}
	if globalMax != v.cap {
		fmt.Fprintf(os.Stderr, "FAIL: cap %d never attained (max=%d)\n", v.cap, globalMax)
		os.Exit(1)
	}
	fmt.Printf("VERIFIED D=%d p=%d q=%d max=%d checkpoints=%d checked=%d leaves=%d\n",
		v.d, v.p, v.q, v.cap, n, totalV, totalL)
}
