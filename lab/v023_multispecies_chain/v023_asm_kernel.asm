; SPDX-License-Identifier: Apache-2.0
; Hand-written x86-64 Microsoft Win64 ABI NASM Assembly verification kernels for Erdős #142 Atlas v0.23.0:
;   1. asm_check_9ap_mod27(uint64_t mask [rcx], uint64_t D [rdx]) -> uint64_t:
;        Exhaustive cyclic 9-AP detector on Z/27Z for steps d = 1..D using x86-64 `bt`.
;        Returns 0 if 9-AP-free for all 1 <= d <= D, else smallest offending step d.
;   2. asm_check_8ap_mod56(uint64_t mask [rcx], uint64_t D [rdx]) -> uint64_t:
;        Exhaustive cyclic 8-AP detector on Z/56Z verifying k=8, D=10 (43/56, first_ap=11).
;   3. asm_k9_step_gap_d8(uint64_t key [rcx], uint64_t gap [rdx], uint64_t D [r8]) -> uint64_t:
;        Exact compressed-state transition for k=9, 1 <= D <= 8 (7*D recent bits + D blocked bits <= 64 bits)
;        using x86-64 `bt`, `tzcnt`, `blsr` in pure 64-bit GPRs.
;        Returns UINT64_MAX (~0ULL) if `gap` is blocked, else next compressed key.
;
; Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

bits 64
default rel

section .text
global asm_check_9ap_mod27
global asm_check_8ap_mod56
global asm_k9_step_gap_d8

; ---------------------------------------------------------------------------
; uint64_t asm_check_9ap_mod27(uint64_t mask [rcx], uint64_t D [rdx])
; ---------------------------------------------------------------------------
asm_check_9ap_mod27:
    push rbx
    push rsi
    push rdi
    push r12

    mov r8, rcx             ; r8 = mask (27 bits)
    mov r9, rdx             ; r9 = D
    mov r10, 1              ; r10 = d = 1..D

.d_loop27:
    cmp r10, r9
    ja .no_ap27
    xor r11, r11            ; r11 = a = 0..26

.a_loop27:
    cmp r11, 27
    jae .next_d27
    mov rax, r11            ; cur = a
    mov r12, 9              ; j counter = 9

.j_loop27:
    bt r8, rax
    jnc .next_a27
    add rax, r10
    cmp rax, 27
    jb .no_wrap27
    sub rax, 27
    cmp rax, 27
    jb .no_wrap27
    xor rdx, rdx
    mov rbx, 27
    div rbx
    mov rax, rdx
.no_wrap27:
    dec r12
    jnz .j_loop27

    ; Found 9-AP at step r10!
    mov rax, r10
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

.next_a27:
    inc r11
    jmp .a_loop27

.next_d27:
    inc r10
    jmp .d_loop27

.no_ap27:
    xor rax, rax
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_check_8ap_mod56(uint64_t mask [rcx], uint64_t D [rdx])
; ---------------------------------------------------------------------------
asm_check_8ap_mod56:
    push rbx
    push rsi
    push rdi
    push r12

    mov r8, rcx
    mov r9, rdx
    mov r10, 1

.d_loop56:
    cmp r10, r9
    ja .no_ap56
    xor r11, r11

.a_loop56:
    cmp r11, 56
    jae .next_d56
    mov rax, r11
    mov r12, 8

.j_loop56:
    bt r8, rax
    jnc .next_a56
    add rax, r10
    cmp rax, 56
    jb .no_wrap56
    sub rax, 56
    cmp rax, 56
    jb .no_wrap56
    xor rdx, rdx
    mov rbx, 56
    div rbx
    mov rax, rdx
.no_wrap56:
    dec r12
    jnz .j_loop56

    mov rax, r10
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

.next_a56:
    inc r11
    jmp .a_loop56

.next_d56:
    inc r10
    jmp .d_loop56

.no_ap56:
    xor rax, rax
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_k9_step_gap_d8(uint64_t key [rcx], uint64_t gap [rdx], uint64_t D [r8])
; Exact k=9 compressed-state transition for 1 <= D <= 8 (recBits = 7*D <= 56).
; ---------------------------------------------------------------------------
asm_k9_step_gap_d8:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14
    push r15

    mov r12, rcx            ; r12 = key
    mov r13, rdx            ; r13 = gap
    mov r14, r8             ; r14 = D

    ; recBits = 7 * D -> r15
    imul r15, r14, 7

    ; maskRec = (1ULL << recBits) - 1 -> rbx
    mov rax, 1
    mov rcx, r15
    shl rax, cl
    dec rax
    mov rbx, rax            ; rbx = maskRec

    ; recent = key & maskRec -> r9
    mov r9, r12
    and r9, rbx

    ; blocked = key >> recBits -> r10
    mov r10, r12
    mov rcx, r15
    shr r10, cl

    ; If gap <= D && ((blocked >> (gap - 1)) & 1), return ~0ULL
    cmp r13, r14
    ja .not_blocked
    lea rcx, [r13 - 1]
    bt r10, rcx
    jnc .not_blocked
    mov rax, -1
    jmp .done_k9

.not_blocked:
    ; shifted = (gap > recBits) ? 1 : ((recent << gap) | 1) -> r11
    ; Note: for D <= 8, max tested bit is 7 * D <= 56 < 64, so 64-bit shl holds bits 0..56 exact!
    cmp r13, r15
    ja .shift_one
    mov r11, r9
    mov rcx, r13
    shl r11, cl
    or r11, 1
    jmp .got_shifted
.shift_one:
    mov r11, 1
.got_shifted:

    ; newBlocked = (gap >= D) ? 0 : (blocked >> gap) -> r10
    cmp r13, r14
    jae .zero_blk
    mov rcx, r13
    shr r10, cl
    jmp .got_blk
.zero_blk:
    xor r10, r10
.got_blk:

    ; maskD = (1ULL << D) - 1 -> rdx
    mov rax, 1
    mov rcx, r14
    shl rax, cl
    dec rax
    mov rdx, rax

    ; cand = (shifted >> 1) & maskD -> rsi
    mov rsi, r11
    shr rsi, 1
    and rsi, rdx

.cand_loop:
    test rsi, rsi
    jz .pack_out
    tzcnt rdi, rsi          ; rdi = sm1 = s - 1
    lea rax, [rdi + 1]      ; rax = s

    ; Check bits 2*s, 3*s, 4*s, 5*s, 6*s, 7*s in shifted (r11) (K-2 = 7!)
    lea rcx, [rax + rax]    ; 2*s
    bt r11, rcx
    jnc .next_cand
    add rcx, rax            ; 3*s
    bt r11, rcx
    jnc .next_cand
    add rcx, rax            ; 4*s
    bt r11, rcx
    jnc .next_cand
    add rcx, rax            ; 5*s
    bt r11, rcx
    jnc .next_cand
    add rcx, rax            ; 6*s
    bt r11, rcx
    jnc .next_cand
    add rcx, rax            ; 7*s
    bt r11, rcx
    jnc .next_cand

    ; All 7 hits -> set bit sm1 in newBlocked (r10)
    bts r10, rdi

.next_cand:
    blsr rsi, rsi
    jmp .cand_loop

.pack_out:
    ; out = (shifted & maskRec) | (newBlocked << recBits)
    and r11, rbx
    mov rcx, r15
    shl r10, cl
    or r11, r10
    mov rax, r11

.done_k9:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret
