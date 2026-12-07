; SPDX-License-Identifier: Apache-2.0
; Hand-written x86-64 Microsoft Win64 ABI NASM Assembly verification kernels
; for Erdős #142 Atlas AG26 Four-Link Universal Frontier Chain:
;   1. asm_check_10ap_modP(uint64_t mask [rcx], uint64_t P [rdx], uint64_t D [r8]) -> uint64_t:
;        Exhaustive cyclic 10-AP detector on Z/PZ for steps d = 1..D using x86-64 `bt`.
;        Returns 0 if 10-AP-free for all 1 <= d <= D, else smallest offending step d.
;   2. asm_has_10ap_end(uint64_t nm [rcx], uint64_t D [rdx]) -> uint64_t:
;        Checks whether bitmask `nm` (bit 0 = current position, bit j = S(pos - j)) contains
;        a 10-AP ending at bit 0 of step 1 <= d <= D using x86-64 `bt`.
;   3. asm_popcnt64(uint64_t x [rcx]) -> uint64_t:
;        Hardware `popcnt` weight of 64-bit mask.
;
; Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

bits 64
default rel

section .text
global asm_check_10ap_modP
global asm_has_10ap_end
global asm_popcnt64

; ---------------------------------------------------------------------------
; uint64_t asm_popcnt64(uint64_t x [rcx])
; ---------------------------------------------------------------------------
asm_popcnt64:
    popcnt rax, rcx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_check_10ap_modP(uint64_t mask [rcx], uint64_t P [rdx], uint64_t D [r8])
; ---------------------------------------------------------------------------
asm_check_10ap_modP:
    push rbx
    push rsi
    push rdi
    push r12
    push r13

    mov r9, rcx             ; r9  = mask
    mov r10, rdx            ; r10 = P
    mov r11, r8             ; r11 = D
    mov rbx, 1              ; rbx = d = 1..D

.d_loop:
    cmp rbx, r11
    ja .no_ap
    xor rsi, rsi            ; rsi = a = 0..P-1

.a_loop:
    cmp rsi, r10
    jae .next_d
    mov rdi, rsi            ; cur = a
    mov r12, 10             ; j counter = 10

.j_loop:
    bt r9, rdi
    jnc .ap_broken
    dec r12
    jz .ap_found
    add rdi, rbx
    cmp rdi, r10
    jb .j_loop
    sub rdi, r10
    jmp .j_loop

.ap_broken:
    inc rsi
    jmp .a_loop

.next_d:
    inc rbx
    jmp .d_loop

.ap_found:
    mov rax, rbx
    jmp .done

.no_ap:
    xor rax, rax

.done:
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_has_10ap_end(uint64_t nm [rcx], uint64_t D [rdx])
; ---------------------------------------------------------------------------
asm_has_10ap_end:
    push rbx
    push rsi
    push rdi

    mov r8, rcx             ; r8 = nm
    mov r9, rdx             ; r9 = D
    mov rbx, 1              ; d = 1..D

.end_d_loop:
    cmp rbx, r9
    ja .end_none
    mov rsi, rbx            ; offset = 1*d
    mov rdi, 9              ; 9 predecessors j = 1..9

.end_j_loop:
    bt r8, rsi
    jnc .end_next_d
    dec rdi
    jz .end_hit
    add rsi, rbx
    jmp .end_j_loop

.end_next_d:
    inc rbx
    jmp .end_d_loop

.end_hit:
    mov rax, 1
    jmp .end_done

.end_none:
    xor rax, rax

.end_done:
    pop rdi
    pop rsi
    pop rbx
    ret
