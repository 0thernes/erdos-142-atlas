; SPDX-License-Identifier: Apache-2.0
; Hand-written x86-64 Microsoft Win64 ABI NASM Assembly verification kernels
; for the Degree-6 Cap-Set Sandwich & Universal Prime-Resonance 4-Link Chain:
;   1. capset_f3_third_asm(uint64_t dim [rcx], uint64_t x [rdx], uint64_t y [r8]) -> uint64_t
;        Exact affine third point -(x + y) mod 3 in F_3^dim.
;   2. capset_dot_i64_i128_asm(const int64_t *a [rcx], const int64_t *b [rdx],
;                              uint64_t len [r8], int64_t *out_lo [r9], int64_t *out_hi [rsp+40])
;        Exact 128-bit signed inner product via hardware 64x64->128 imul + add/adc.
;   3. capset_ymodk3_class_asm(uint64_t k [rcx], uint64_t a [rdx], uint64_t b [r8], uint64_t c [r9]) -> uint64_t
;        Exact count of distinct residues among {a, b, c} mod k (returns 1, 2, or 3).

bits 64
default rel

section .text
global capset_f3_third_asm
global capset_dot_i64_i128_asm
global capset_ymodk3_class_asm

; ---------------------------------------------------------------------------
; uint64_t capset_f3_third_asm(uint64_t dim [rcx], uint64_t x [rdx], uint64_t y [r8])
; ---------------------------------------------------------------------------
capset_f3_third_asm:
    push rbx
    push rsi
    push rdi
    push r12
    push r13

    mov r12, rcx            ; dim counter
    mov rsi, rdx            ; x
    mov rdi, r8             ; y
    xor r13, r13            ; res = 0
    mov r9, 1               ; p3 = 1
    mov r10, 3              ; constant 3

.f3_loop:
    test r12, r12
    jz .f3_done

    ; xd = rsi % 3, rsi /= 3
    mov rax, rsi
    xor rdx, rdx
    div r10
    mov rsi, rax
    mov rbx, rdx            ; xd

    ; yd = rdi % 3, rdi /= 3
    mov rax, rdi
    xor rdx, rdx
    div r10
    mov rdi, rax
    add rbx, rdx            ; xd + yd

    ; zd = (6 - (xd + yd)) % 3
    mov rax, 6
    sub rax, rbx
    xor rdx, rdx
    div r10                 ; rdx = zd

    ; res += zd * p3
    imul rdx, r9
    add r13, rdx

    ; p3 *= 3
    imul r9, r9, 3
    dec r12
    jmp .f3_loop

.f3_done:
    mov rax, r13
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; void capset_dot_i64_i128_asm(const int64_t *a [rcx], const int64_t *b [rdx],
;                              uint64_t len [r8], int64_t *out_lo [r9], int64_t *out_hi [rsp+40])
; ---------------------------------------------------------------------------
capset_dot_i64_i128_asm:
    push rbx
    push rsi
    push rdi
    ; Stack offset: 3 pushes = 24 bytes; original [rsp+40] is now at [rsp+64]
    mov r10, [rsp + 64]     ; out_hi ptr
    mov rsi, rcx            ; a
    mov rdi, rdx            ; b
    xor rbx, rbx            ; acc_lo = 0
    xor r11, r11            ; acc_hi = 0
    xor rcx, rcx            ; idx = 0

.dot_loop:
    cmp rcx, r8
    jae .dot_done
    mov rax, [rsi + rcx*8]
    imul qword [rdi + rcx*8] ; signed 64x64 -> rdx:rax
    add rbx, rax
    adc r11, rdx
    inc rcx
    jmp .dot_loop

.dot_done:
    mov [r9], rbx
    mov [r10], r11
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t capset_ymodk3_class_asm(uint64_t k [rcx], uint64_t a [rdx], uint64_t b [r8], uint64_t c [r9])
; ---------------------------------------------------------------------------
capset_ymodk3_class_asm:
    push rbx
    push rsi

    mov r10, rcx            ; k
    mov rax, rdx
    xor rdx, rdx
    div r10
    mov rbx, rdx            ; ra = a % k

    mov rax, r8
    xor rdx, rdx
    div r10
    mov rsi, rdx            ; rb = b % k

    mov rax, r9
    xor rdx, rdx
    div r10
    mov r11, rdx            ; rc = c % k

    cmp rbx, rsi
    jne .ab_neq
    cmp rsi, r11
    jne .ret_2
    mov rax, 1              ; all 3 equal
    jmp .cls_done

.ab_neq:
    cmp rbx, r11
    je .ret_2
    cmp rsi, r11
    je .ret_2
    mov rax, 3              ; all 3 distinct
    jmp .cls_done

.ret_2:
    mov rax, 2              ; exactly 2 equal

.cls_done:
    pop rsi
    pop rbx
    ret
