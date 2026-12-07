; SPDX-License-Identifier: Apache-2.0
; Standalone NASM x86-64 Assembly Kernel (Windows x64 ABI) for v0.22.0 4-Link Frontier Chain:
;   1. asm_popcnt64: Hardware popcount of a 64-bit mask.
;   2. asm_quad_form_i64: Exact integer quadratic form v^T M v for Link 1 critical-boundary PSD checks.
;   3. asm_check_order64_ap4_free: Exact 64-bit bitmask verifier (`bt`) for Link 2's
;      central-N_8 order-64 exponent-4 (1, 7, 56, 0) groups!
;
; Assemble: nasm -f win64 v022_x64_kernel.asm -o v022_x64_kernel.obj
; Link:     gcc -O3 -std=c11 -Wall -Wextra -Werror verify_v022_asm.c v022_x64_kernel.obj -o verify_v022_asm.exe

default rel
section .text

global asm_popcnt64
asm_popcnt64:
    popcnt rax, rcx
    ret

global asm_quad_form_i64
asm_quad_form_i64:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14

    xor rax, rax
    test rcx, rcx
    jle .qf_done

    xor r9, r9
    mov r10, r8
.qf_outer:
    mov r11, [rdx + r9*8]
    xor r12, r12
    xor r13, r13
.qf_inner:
    mov r14, [rdx + r13*8]
    imul r14, [r10 + r13*8]
    add r12, r14
    inc r13
    cmp r13, rcx
    jl .qf_inner

    imul r12, r11
    add rax, r12

    lea r10, [r10 + rcx*8]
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

global asm_check_order64_ap4_free
asm_check_order64_ap4_free:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14
    push r15

    mov r12, rcx
    mov r13, rdx

    mov r8, 1
.u_loop:
    cmp r8, 8
    jge .is_free
    movzx r9, byte [r13 + r8]

    xor r10, r10
.x_loop:
    cmp r10, 8
    jge .next_u

    mov rcx, r10
    shl rcx, 3
    mov rax, r12
    shr rax, cl
    and rax, 0xFF

    xor r11, r11
    xor r14, r14
.z1_loop:
    cmp r11, 8
    jge .z1_done
    bt rax, r11
    jnc .z1_next
    mov rdi, r11
    xor rdi, r9
    bt rax, rdi
    jnc .z1_next
    mov r14, 1
    jmp .z1_done
.z1_next:
    inc r11
    jmp .z1_loop
.z1_done:
    test r14, r14
    jz .next_x

    mov rcx, r10
    xor rcx, r8
    shl rcx, 3
    mov rbx, r12
    shr rbx, cl
    and rbx, 0xFF

    xor r11, r11
.z2_loop:
    cmp r11, 8
    jge .next_x
    bt rbx, r11
    jnc .z2_next
    mov rdi, r11
    xor rdi, r9
    bt rbx, rdi
    jnc .z2_next
    xor rax, rax
    jmp .ret_done
.z2_next:
    inc r11
    jmp .z2_loop

.next_x:
    inc r10
    jmp .x_loop

.next_u:
    inc r8
    jmp .u_loop

.is_free:
    mov rax, 1
.ret_done:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret
