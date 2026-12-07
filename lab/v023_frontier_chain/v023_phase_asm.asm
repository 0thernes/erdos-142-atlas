; SPDX-License-Identifier: Apache-2.0
; Hand-written x86-64 Microsoft Win64 ABI NASM Assembly kernels for Erdos #142 Atlas v0.23.0:
;   1. v023_third3_asm(uint64_t x [rcx], uint64_t y [rdx]) -> uint64_t
;        Exact F_3^3 third-collinear-point arithmetic -(x + y) mod 3 on 3 base-3 digits.
;   2. v023_dot_i64_asm(const int64_t *a [rcx], const int64_t *b [rdx], uint64_t n [r8]) -> int64_t
;        Exact signed 64-bit inner product used to audit the 44 shifted-Cholesky squares & dual trace.
;   3. v023_popcnt64_asm(uint64_t x [rcx]) -> uint64_t
;        Hardware POPCNT instruction wrapper for Maker-Breaker and F_3^3 bitmask verification.

bits 64
default rel

section .text
global v023_third3_asm
global v023_dot_i64_asm
global v023_popcnt64_asm

; ---------------------------------------------------------------------------
; uint64_t v023_third3_asm(uint64_t x [rcx], uint64_t y [rdx])
; Computes c0 + 3*c1 + 9*c2 where cj = (6 - xj - yj) % 3
; ---------------------------------------------------------------------------
v023_third3_asm:
    push rbx
    push r12
    push r13

    mov r8, rcx        ; x
    mov r9, rdx        ; y
    mov r10, 3         ; divisor = 3

    ; Digit 0: x0 = x % 3, y0 = y % 3
    mov rax, r8
    xor rdx, rdx
    div r10            ; rax = x/3, rdx = x0
    mov r8, rax
    mov r11, rdx       ; r11 = x0

    mov rax, r9
    xor rdx, rdx
    div r10            ; rax = y/3, rdx = y0
    mov r9, rax
    mov rax, 6
    sub rax, r11
    sub rax, rdx
    xor rdx, rdx
    div r10            ; rdx = c0
    mov r12, rdx       ; acc = c0

    ; Digit 1: x1 = (x/3) % 3, y1 = (y/3) % 3
    mov rax, r8
    xor rdx, rdx
    div r10            ; rax = x/9, rdx = x1
    mov r8, rax
    mov r11, rdx

    mov rax, r9
    xor rdx, rdx
    div r10            ; rax = y/9, rdx = y1
    mov r9, rax
    mov rax, 6
    sub rax, r11
    sub rax, rdx
    xor rdx, rdx
    div r10            ; rdx = c1
    lea r12, [r12 + rdx*2]
    add r12, rdx       ; acc += 3*c1

    ; Digit 2: x2 = (x/9) % 3, y2 = (y/9) % 3
    mov rax, r8
    xor rdx, rdx
    div r10            ; rdx = x2
    mov r11, rdx

    mov rax, r9
    xor rdx, rdx
    div r10            ; rdx = y2
    mov rax, 6
    sub rax, r11
    sub rax, rdx
    xor rdx, rdx
    div r10            ; rdx = c2
    imul rdx, rdx, 9
    add r12, rdx       ; acc += 9*c2

    mov rax, r12
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; int64_t v023_dot_i64_asm(const int64_t *a [rcx], const int64_t *b [rdx], uint64_t n [r8])
; ---------------------------------------------------------------------------
v023_dot_i64_asm:
    xor rax, rax
    test r8, r8
    jz .dot_done
.dot_loop:
    mov r9, [rcx]
    imul r9, [rdx]
    add rax, r9
    add rcx, 8
    add rdx, 8
    dec r8
    jnz .dot_loop
.dot_done:
    ret

; ---------------------------------------------------------------------------
; uint64_t v023_popcnt64_asm(uint64_t x [rcx])
; ---------------------------------------------------------------------------
v023_popcnt64_asm:
    popcnt rax, rcx
    ret
