; SPDX-License-Identifier: Apache-2.0
; Hand-written x86-64 Microsoft Win64 ABI NASM Assembly verification kernels
; for Erdos #142 Atlas v0.23.0:
;   1. v023_equi7_orb_asm(uint64_t x0 [rcx], uint64_t x1 [rdx], uint64_t x2 [r8]) -> uint64_t
;        Exact primitive mod-7 equianharmonic j=0 classifier returning 136, 137, or 138.
;   2. v023_rook_recur_asm(uint64_t r_a_bm1 [rcx], uint64_t r_am1_bm1 [rdx], uint64_t a [r8]) -> uint64_t
;        Exact Rook-polynomial recurrence r(a, b) = r(a, b-1) + a * r(a-1, b-1).
;   3. v023_twin_count_asm(const uint64_t *edges [rcx], uint64_t n_edges [rdx], uint64_t rset [r8]) -> uint64_t
;        Hardware POPCNT completion counter for r-subsets in (r+1)-uniform AP hypergraphs.

bits 64
default rel

section .text
global v023_equi7_orb_asm
global v023_rook_recur_asm
global v023_twin_count_asm

; ---------------------------------------------------------------------------
; uint64_t v023_equi7_orb_asm(uint64_t x0 [rcx], uint64_t x1 [rdx], uint64_t x2 [r8])
; ---------------------------------------------------------------------------
v023_equi7_orb_asm:
    push rbx
    push rsi
    push rdi
    push r12

    ; Sort (rcx, rdx, r8) ascending into (r9, r10, r11)
    mov r9, rcx
    mov r10, rdx
    mov r11, r8

    cmp r9, r10
    jbe .s1_ok
    xchg r9, r10
.s1_ok:
    cmp r10, r11
    jbe .s2_ok
    xchg r10, r11
.s2_ok:
    cmp r9, r10
    jbe .s3_ok
    xchg r9, r10
.s3_ok:

    ; d1 = r10 - r9 (in rsi), d2 = r11 - r9 (in rdi)
    mov rsi, r10
    sub rsi, r9
    mov rdi, r11
    sub rdi, r9

    mov r12, 7              ; divisor 7

.strip_loop:
    test rsi, rsi
    jz .strip_done
    test rdi, rdi
    jz .strip_done

    mov rax, rsi
    xor rdx, rdx
    div r12                 ; rax = rsi/7, rdx = rsi%7
    test rdx, rdx
    jnz .strip_done
    mov rbx, rax            ; save rsi/7

    mov rax, rdi
    xor rdx, rdx
    div r12                 ; rax = rdi/7, rdx = rdi%7
    test rdx, rdx
    jnz .strip_done

    mov rsi, rbx
    mov rdi, rax
    jmp .strip_loop

.strip_done:
    ; a = rsi % 7 -> r9
    mov rax, rsi
    xor rdx, rdx
    div r12
    mov r9, rdx

    ; b = rdi % 7 -> r10
    mov rax, rdi
    xor rdx, rdx
    div r12
    mov r10, rdx

    ; c = (b + 7 - a) % 7 -> r11
    mov rax, r10
    add rax, 7
    sub rax, r9
    xor rdx, rdx
    div r12
    mov r11, rdx

    ; if a == 0 || b == 0 || c == 0 -> return 137
    test r9, r9
    jz .ret_137
    test r10, r10
    jz .ret_137
    test r11, r11
    jz .ret_137

    ; q = (a*a + b*b + 6*a*b) % 7
    mov rax, r9
    imul rax, r9            ; a*a
    mov rbx, r10
    imul rbx, r10           ; b*b
    add rax, rbx
    mov rbx, r9
    imul rbx, r10
    imul rbx, rbx, 6
    add rax, rbx
    xor rdx, rdx
    div r12
    test rdx, rdx
    jz .ret_138

    mov rax, 136
    jmp .done
.ret_137:
    mov rax, 137
    jmp .done
.ret_138:
    mov rax, 138
.done:
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t v023_rook_recur_asm(uint64_t r_a_bm1 [rcx], uint64_t r_am1_bm1 [rdx], uint64_t a [r8])
; ---------------------------------------------------------------------------
v023_rook_recur_asm:
    mov rax, rdx
    imul rax, r8
    add rax, rcx
    ret

; ---------------------------------------------------------------------------
; uint64_t v023_twin_count_asm(const uint64_t *edges [rcx], uint64_t n_edges [rdx], uint64_t rset [r8])
; ---------------------------------------------------------------------------
v023_twin_count_asm:
    xor rax, rax            ; count = 0
    xor r9, r9              ; i = 0
.edge_loop:
    cmp r9, rdx
    jae .twin_done
    mov r10, [rcx + r9*8]
    mov r11, r10
    and r11, r8
    cmp r11, r8
    jne .next_edge
    xor r10, r8
    popcnt r11, r10
    cmp r11, 1
    jne .next_edge
    inc rax
.next_edge:
    inc r9
    jmp .edge_loop
.twin_done:
    ret
