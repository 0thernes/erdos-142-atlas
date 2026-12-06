; SPDX-License-Identifier: Apache-2.0
; Standalone NASM x86-64 Assembly Kernel (Windows x64 ABI) for Exact Integer
; Lasserre Quadratic Form Evaluation, Weighted AM-GM Margin Check, and
; 4-AP/5-AP/6-AP Bitmask Step Verification!
;
; Assemble: nasm -f win64 lasserre_u_kernel.asm -o lasserre_u_kernel.obj
; Link:     gcc -O3 -std=c11 -Wall -Wextra -Werror verify_higher_lasserre_asm.c lasserre_u_kernel.obj -o verify_asm.exe
;
; Windows x64 ABI:
;   Args: RCX, RDX, R8, R9, [RSP+40], ...
;   Return: RAX
;   Callee-saved: RBX, RBP, RDI, RSI, R12, R13, R14, R15

default rel
section .text

; -----------------------------------------------------------------------------
; int64_t asm_quad_form_i64(int64_t n, const int64_t *v, const int64_t *M)
; Computes exact integer quadratic form sum_{i=0}^{n-1} sum_{j=0}^{n-1} v[i] * v[j] * M[i*n + j]
;   RCX = n
;   RDX = v
;   R8  = M (row-major n x n int64 matrix)
; -----------------------------------------------------------------------------
global asm_quad_form_i64
asm_quad_form_i64:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14

    xor rax, rax            ; total = 0
    test rcx, rcx
    jle .qf_done

    xor r9, r9              ; i = 0
    mov r10, r8             ; row_ptr = M
.qf_outer:
    mov r11, [rdx + r9*8]   ; vi = v[i]
    xor r12, r12            ; row_sum = 0
    xor r13, r13            ; j = 0
.qf_inner:
    mov r14, [rdx + r13*8]  ; vj = v[j]
    imul r14, [r10 + r13*8] ; vj * M[i*n + j]
    add r12, r14            ; row_sum += vj * M[i*n + j]
    inc r13
    cmp r13, rcx
    jl .qf_inner

    imul r12, r11           ; vi * row_sum
    add rax, r12            ; total += vi * row_sum

    lea r10, [r10 + rcx*8]  ; row_ptr += n * 8
    inc r9
    cmp r9, rcx
    jl .qf_outer

.qf_done:
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; -----------------------------------------------------------------------------
; int64_t asm_check_periodic_kap_free(uint64_t mask, int64_t P, int64_t k, int64_t D)
; Verifies whether periodic subset `mask` of [0, P) (P <= 64) avoids ALL k-APs
; with step d in [1, D] (mod P).
; Returns 1 if completely k-AP-free for steps 1..D, 0 if any k-AP is found!
;   RCX = mask (bit i = 1 iff i in W)
;   RDX = P (period <= 64)
;   R8  = k (progression length >= 3)
;   R9  = D (max forbidden step)
; -----------------------------------------------------------------------------
global asm_check_periodic_kap_free
asm_check_periodic_kap_free:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14
    push r15

    mov r12, rcx            ; mask
    mov r13, rdx            ; P
    mov r14, r8             ; k
    mov r15, r9             ; D

    mov rbx, 1              ; d = 1
.d_loop:
    cmp rbx, r15
    jg .ap_free_ok

    xor rsi, rsi            ; a = 0
.a_loop:
    cmp rsi, r13
    jge .next_d

    ; Check if all (a + i*d) mod P are set in mask, for i = 0..k-1
    mov rdi, rsi            ; cur = a
    xor r10, r10            ; i = 0
    mov r11, 1              ; all_in = 1
.i_loop:
    cmp r10, r14
    jge .check_hit
    ; test bit (cur) of r12
    bt r12, rdi
    jc .bit_ok
    xor r11, r11            ; all_in = 0
    jmp .check_hit
.bit_ok:
    ; cur = (cur + d) % P
    add rdi, rbx
.mod_loop:
    cmp rdi, r13
    jl .mod_done
    sub rdi, r13
    jmp .mod_loop
.mod_done:
    inc r10
    jmp .i_loop

.check_hit:
    test r11, r11
    jnz .ap_found           ; found a k-AP! return 0

    inc rsi
    jmp .a_loop

.next_d:
    inc rbx
    jmp .d_loop

.ap_found:
    xor rax, rax
    jmp .ap_ret

.ap_free_ok:
    mov rax, 1
.ap_ret:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; -----------------------------------------------------------------------------
; int64_t asm_weighted_amgm_margin(int64_t a, int64_t b, int64_t c, int64_t x, int64_t y)
; Computes exact pure-integer margin: a*x^2 + b*y^2 - 2*c*x*y
;   RCX = a, RDX = b, R8 = c, R9 = x, [RSP+40] = y (before pushes -> RSP+40)
; -----------------------------------------------------------------------------
global asm_weighted_amgm_margin
asm_weighted_amgm_margin:
    mov r10, [rsp + 40]     ; y
    mov rax, r9             ; x
    imul rax, r9            ; x^2
    imul rax, rcx           ; a * x^2
    mov r11, r10            ; y
    imul r11, r10           ; y^2
    imul r11, rdx           ; b * y^2
    add rax, r11            ; a*x^2 + b*y^2
    mov r11, r8             ; c
    imul r11, r9            ; c*x
    imul r11, r10           ; c*x*y
    shl r11, 1              ; 2*c*x*y
    sub rax, r11            ; a*x^2 + b*y^2 - 2*c*x*y
    ret
