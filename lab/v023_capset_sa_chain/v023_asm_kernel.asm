; SPDX-License-Identifier: Apache-2.0
; Hand-written x86-64 NASM Assembly Kernel (Windows x64 ABI: rcx, rdx, r8, r9)
; for Erdős #142 Atlas v0.23.0:
;   1. asm_f3_third_point(uint64_t a, uint64_t b, uint64_t n):
;      Computes c in F_3^n (base-3 encoded in [0, 3^n)) with a + b + c = 0 (mod 3)
;      coordinatewise, i.e., the unique third point completing an affine line in F_3^n.
;   2. asm_f3_has_collinear_triple(const uint64_t *pts, uint64_t len, uint64_t n):
;      Returns 1 iff pts[0..len-1] contains 3 distinct collinear points in F_3^n, else 0.
;   3. asm_rook_sa2_poly(uint64_t k, uint64_t *out_num, uint64_t *out_den):
;      Computes exact (k^3 - 4k^2 + 6k - 3) and (k^3 - 3k^2 + 5k - 2) in 64-bit registers.

default rel
section .text

global asm_f3_third_point
global asm_f3_has_collinear_triple
global asm_rook_sa2_poly

; uint64_t asm_f3_third_point(uint64_t a [rcx], uint64_t b [rdx], uint64_t n [r8])
asm_f3_third_point:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14

    mov r12, rcx        ; a
    mov r13, rdx        ; b
    mov r14, r8         ; n (loop counter)
    xor rsi, rsi        ; acc = 0
    mov rdi, 1          ; p3 = 1
    mov rbx, 3          ; divisor = 3

.loop_trit:
    test r14, r14
    jz .done_trit

    ; a_digit = r12 % 3; r12 /= 3
    mov rax, r12
    xor rdx, rdx
    div rbx
    mov r12, rax
    mov r9, rdx         ; r9 = da

    ; b_digit = r13 % 3; r13 /= 3
    mov rax, r13
    xor rdx, rdx
    div rbx
    mov r13, rax
    mov r10, rdx        ; r10 = db

    ; dc = (6 - da - db) % 3
    mov rax, 6
    sub rax, r9
    sub rax, r10
    xor rdx, rdx
    div rbx             ; rdx = dc in {0, 1, 2}

    ; acc += dc * p3
    imul rdx, rdi
    add rsi, rdx

    ; p3 *= 3
    imul rdi, rdi, 3
    dec r14
    jmp .loop_trit

.done_trit:
    mov rax, rsi
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; uint64_t asm_f3_has_collinear_triple(const uint64_t *pts [rcx], uint64_t len [rdx], uint64_t n [r8])
asm_f3_has_collinear_triple:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14
    push r15
    sub rsp, 32         ; shadow space for Windows x64 ABI calls

    mov r12, rcx        ; pts
    mov r13, rdx        ; len
    mov r14, r8         ; n
    xor rbx, rbx        ; i = 0

.loop_i:
    cmp rbx, r13
    jae .no_line
    lea rsi, [rbx + 1]  ; j = i + 1

.loop_j:
    cmp rsi, r13
    jae .next_i

    mov rcx, [r12 + rbx*8]
    mov rdx, [r12 + rsi*8]
    cmp rcx, rdx
    je .next_j          ; require distinct points

    mov r8, r14
    call asm_f3_third_point
    mov r15, rax        ; third point c

    ; Search k = j + 1 .. len - 1 for pts[k] == c
    lea rdi, [rsi + 1]
.loop_k:
    cmp rdi, r13
    jae .next_j
    mov rax, [r12 + rdi*8]
    cmp rax, r15
    je .found_line
    inc rdi
    jmp .loop_k

.next_j:
    inc rsi
    jmp .loop_j

.next_i:
    inc rbx
    jmp .loop_i

.found_line:
    mov rax, 1
    add rsp, 32
    pop r15
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

.no_line:
    xor rax, rax
    add rsp, 32
    pop r15
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; void asm_rook_sa2_poly(uint64_t k [rcx], uint64_t *out_num [rdx], uint64_t *out_den [r8])
asm_rook_sa2_poly:
    mov r9, rcx
    imul r9, rcx        ; k^2
    mov r10, r9
    imul r10, rcx       ; k^3

    ; num = k^3 - 4*k^2 + 6*k - 3
    mov rax, r10
    mov r11, r9
    shl r11, 2          ; 4*k^2
    sub rax, r11
    imul r11, rcx, 6
    add rax, r11
    sub rax, 3
    mov [rdx], rax

    ; den = k^3 - 3*k^2 + 5*k - 2
    mov rax, r10
    imul r11, r9, 3
    sub rax, r11
    imul r11, rcx, 5
    add rax, r11
    sub rax, 2
    mov [r8], rax
    ret
