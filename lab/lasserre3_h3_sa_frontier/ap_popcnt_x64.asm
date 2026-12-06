; x86-64 Windows x64 ABI (Microsoft fastcall: rcx, rdx, r8, r9; callee-saved: rbx, rsi, rdi)
; Hardware POPCNT + bit-parallel k-AP detector for 64-bit bitmasks (N <= 64).
; Assembled via: nasm -f win64 ap_popcnt_x64.asm -o ap_popcnt_x64.obj

default rel
section .text

global popcnt_u64_asm
global has_kap_u64_asm

; uint32_t popcnt_u64_asm(uint64_t mask)
popcnt_u64_asm:
    popcnt rax, rcx
    ret

; uint32_t has_kap_u64_asm(uint64_t mask, uint32_t n, uint32_t k)
; Bit-parallel intersection: acc = mask & (mask >> d) & (mask >> 2d) & ... & (mask >> (k-1)d).
; Returns 1 iff any k-AP of step d in [1, (n-1)/(k-1)] lies in mask.
has_kap_u64_asm:
    cmp r8d, 2
    jb .ret_one_fast
    cmp edx, r8d
    jb .ret_zero_fast

    push rbx
    mov rbx, rcx            ; rbx = mask (preserved across loop)

    ; max_d = (n - 1) / (k - 1)
    mov eax, edx
    dec eax                 ; eax = n - 1
    mov r9d, r8d
    dec r9d                 ; r9d = k - 1
    xor edx, edx
    div r9d                 ; eax = max_d
    mov r10d, eax           ; r10d = max_d
    mov r11d, 1             ; r11d = d = 1

.d_loop:
    cmp r11d, r10d
    ja .ret_zero

    mov rax, rbx            ; acc = mask
    mov rdx, rbx            ; cur = mask
    mov ecx, r11d           ; cl = shift amount d (1..63)
    mov r8d, r9d            ; inner counter = k - 1

.t_loop:
    shr rdx, cl
    and rax, rdx
    jz .next_d
    dec r8d
    jnz .t_loop

    ; acc != 0 -> found a k-AP of step d!
    mov eax, 1
    pop rbx
    ret

.next_d:
    inc r11d
    jmp .d_loop

.ret_zero:
    xor eax, eax
    pop rbx
    ret

.ret_one_fast:
    mov eax, 1
    ret

.ret_zero_fast:
    xor eax, eax
    ret
