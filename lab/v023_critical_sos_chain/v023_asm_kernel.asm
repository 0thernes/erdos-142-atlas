; SPDX-License-Identifier: Apache-2.0
; Hand-written x86-64 Microsoft Win64 ABI NASM Assembly kernels for Erdős #142 Atlas v0.23.0:
;   1. asm_dot128_i64(const int64_t *a [rcx], const int64_t *b [rdx], uint64_t n [r8],
;                     int64_t *out_lo [r9], int64_t *out_hi [[rsp+40]])
;        Exact 128-bit signed inner product using x86-64 `imul` (64x64->128) + `add`/`adc` carry chain.
;        Used in Link 2B (p=23 1,795x1,795 23-circulant congruence) and Link 4 (Q8 N=49 404x1,226 SoS).
;   2. asm_has_3ap_mod(uint64_t p [rcx], uint64_t mask [rdx]) -> uint64_t
;        Exact cyclic 3-AP detector on Z/pZ using x86-64 `bt` and `div`. Returns 1 if 3-AP present else 0.
;   3. asm_popcnt64(uint64_t x [rcx]) -> uint64_t
;        Hardware x86-64 `popcnt` instruction.

bits 64
default rel

section .text
global asm_dot128_i64
global asm_has_3ap_mod
global asm_popcnt64

; ---------------------------------------------------------------------------
; void asm_dot128_i64(const int64_t *a [rcx], const int64_t *b [rdx],
;                     uint64_t n [r8], int64_t *out_lo [r9], int64_t *out_hi [[rsp+40]])
; ---------------------------------------------------------------------------
asm_dot128_i64:
    push rbx
    push rsi
    push rdi
    push r12
    ; 4 pushes = 32 bytes; 5th arg was at [rsp_entry + 40], now at [rsp + 72]
    mov r12, [rsp + 72]     ; r12 = out_hi

    mov rsi, rcx            ; rsi = a
    mov rdi, rdx            ; rdi = b
    xor r10, r10            ; r10 = acc_lo
    xor r11, r11            ; r11 = acc_hi
    test r8, r8
    jz .done

.loop:
    mov rax, [rsi]
    imul qword [rdi]        ; signed 128-bit product in rdx:rax
    add r10, rax
    adc r11, rdx
    add rsi, 8
    add rdi, 8
    dec r8
    jnz .loop

.done:
    mov [r9], r10
    mov [r12], r11
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_has_3ap_mod(uint64_t p [rcx], uint64_t mask [rdx])
; Returns 1 if subset `mask` of Z/pZ contains a non-trivial 3-AP, else 0.
; ---------------------------------------------------------------------------
asm_has_3ap_mod:
    push rbx
    push rsi
    push rdi
    push r12
    push r13

    mov r8, rcx             ; r8 = p
    mov r9, rdx             ; r9 = mask
    xor r10, r10            ; r10 = a = 0..p-1

.a_loop:
    cmp r10, r8
    jae .no_ap
    bt r9, r10
    jnc .next_a
    xor r11, r11            ; r11 = b = 0..p-1

.b_loop:
    cmp r11, r8
    jae .next_a
    cmp r11, r10
    je .next_b
    bt r9, r11
    jnc .next_b

    ; c = (2*b + p - a) % p
    lea rax, [r11 + r11]
    add rax, r8
    sub rax, r10
    xor rdx, rdx
    div r8                  ; rdx = c
    cmp rdx, r10
    je .next_b
    cmp rdx, r11
    je .next_b
    bt r9, rdx
    jc .found_ap

.next_b:
    inc r11
    jmp .b_loop

.next_a:
    inc r10
    jmp .a_loop

.found_ap:
    mov rax, 1
    jmp .ret

.no_ap:
    xor rax, rax

.ret:
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_popcnt64(uint64_t x [rcx])
; ---------------------------------------------------------------------------
asm_popcnt64:
    popcnt rax, rcx
    ret
