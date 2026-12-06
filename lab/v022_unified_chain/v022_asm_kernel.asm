; SPDX-License-Identifier: Apache-2.0
; Hand-written x86-64 Microsoft Win64 ABI NASM Assembly verification kernels for Erdős #142 Atlas v0.22.0:
;   1. asm_negsum7_f3(uint64_t a, uint64_t b) -> uint64_t:
;        Exact 7-trit F_3^7 negation-sum (-a - b mod 3) in pure GPR registers (ZeHua Lu 2026 Link 3).
;   2. asm_check_8ap_mod56(uint64_t mask, uint64_t D) -> uint64_t:
;        Exhaustive cyclic 8-AP detector on Z/56Z for steps d = 1..D using x86-64 `bt` (k=8 Link 4).
;        Returns 0 if 8-AP-free for all 1 <= d <= D, else returns the smallest offending step d.
;   3. asm_k8_step_gap(uint64_t key, uint64_t gap, uint64_t D) -> uint64_t:
;        Exact compressed-state transition for k=8, D<=9 (7*D <= 63 bits) using `tzcnt`/`blsr`.
;        Returns UINT64_MAX (~0ULL) if `gap` is blocked, else next compressed key.

bits 64
default rel

section .text
global asm_negsum7_f3
global asm_check_8ap_mod56
global asm_k8_step_gap

; ---------------------------------------------------------------------------
; uint64_t asm_negsum7_f3(uint64_t a [rcx], uint64_t b [rdx])
; ---------------------------------------------------------------------------
asm_negsum7_f3:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14

    mov r8, rcx             ; r8 = a
    mov r9, rdx             ; r9 = b
    xor r10, r10            ; r10 = result
    mov r11, 1              ; r11 = pow3 (1, 3, 9, ..., 729)
    mov r12, 7              ; r12 = loop counter (7 trits)
    mov r13, 3              ; r13 = constant 3

.trit_loop:
    ; a / 3, a % 3
    mov rax, r8
    xor rdx, rdx
    div r13
    mov r8, rax             ; a /= 3
    mov rsi, rdx            ; da = a % 3

    ; b / 3, b % 3
    mov rax, r9
    xor rdx, rdx
    div r13
    mov r9, rax             ; b /= 3
    mov rdi, rdx            ; db = b % 3

    ; d = (6 - da - db) % 3
    mov rax, 6
    sub rax, rsi
    sub rax, rdi
    xor rdx, rdx
    div r13                 ; rdx = d in {0, 1, 2}

    ; result += d * pow3
    imul rdx, r11
    add r10, rdx

    ; pow3 *= 3
    imul r11, r11, 3
    dec r12
    jnz .trit_loop

    mov rax, r10
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_check_8ap_mod56(uint64_t mask [rcx], uint64_t D [rdx])
; Returns 0 if 8-AP-free for all 1 <= d <= D, else smallest step d with an 8-AP.
; ---------------------------------------------------------------------------
asm_check_8ap_mod56:
    push rbx
    push rsi
    push rdi
    push r12

    mov r8, rcx             ; r8 = mask (56 bits)
    mov r9, rdx             ; r9 = D
    mov r10, 1              ; r10 = d = 1..D

.d_loop:
    cmp r10, r9
    ja .no_ap
    xor r11, r11            ; r11 = a = 0..55

.a_loop:
    cmp r11, 56
    jae .next_d
    mov rax, r11            ; cur = a
    mov r12, 8              ; j counter = 8

.j_loop:
    bt r8, rax
    jnc .next_a             ; bit is 0 -> no 8-AP starting here
    add rax, r10            ; cur += d
    cmp rax, 56
    jb .no_wrap
    sub rax, 56             ; since d <= 55, single subtract wraps mod 56
    cmp rax, 56
    jb .no_wrap
    ; general fallback if d >= 56
    xor rdx, rdx
    mov rbx, 56
    div rbx
    mov rax, rdx
.no_wrap:
    dec r12
    jnz .j_loop

    ; Found an 8-AP of step d! Return d!
    mov rax, r10
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

.next_a:
    inc r11
    jmp .a_loop

.next_d:
    inc r10
    jmp .d_loop

.no_ap:
    xor rax, rax
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint64_t asm_k8_step_gap(uint64_t key [rcx], uint64_t gap [rdx], uint64_t D [r8])
; Valid for k=8, 1 <= D <= 9 (recBits = 6*D <= 54, recBits + D = 7*D <= 63).
; Returns ~0ULL if blocked, else next compressed key.
; ---------------------------------------------------------------------------
asm_k8_step_gap:
    push rbx
    push rsi
    push rdi
    push r12
    push r13
    push r14

    mov r11, rcx            ; r11 = key
    mov r12, rdx            ; r12 = gap
    ; r8 = D

    ; recBits = 6 * D -> r9
    lea r9, [r8 + r8*2]
    shl r9, 1               ; r9 = recBits (<= 54)

    ; maskRec = (1 << recBits) - 1 -> r10
    mov rax, 1
    mov rcx, r9
    shl rax, cl
    dec rax
    mov r10, rax            ; r10 = maskRec

    ; recent = key & maskRec -> rsi
    mov rsi, r11
    and rsi, r10

    ; blocked = key >> recBits -> rdi
    mov rdi, r11
    mov rcx, r9
    shr rdi, cl

    ; if (gap <= D && ((blocked >> (gap - 1)) & 1)) return ~0ULL
    cmp r12, r8
    ja .not_blocked
    lea rcx, [r12 - 1]
    bt rdi, rcx
    jc .ret_blocked

.not_blocked:
    ; shifted = (gap > recBits) ? 1 : ((recent << gap) | 1) -> rbx
    cmp r12, r9
    ja .sh_one
    mov rbx, rsi
    mov rcx, r12
    shl rbx, cl
    or rbx, 1
    jmp .sh_done
.sh_one:
    mov rbx, 1
.sh_done:

    ; newBlocked = (gap >= D) ? 0 : (blocked >> gap) -> r13
    cmp r12, r8
    jae .nb_zero
    mov r13, rdi
    mov rcx, r12
    shr r13, cl
    jmp .nb_done
.nb_zero:
    xor r13, r13
.nb_done:

    ; maskD = (1 << D) - 1 -> r14
    mov rax, 1
    mov rcx, r8
    shl rax, cl
    dec rax
    mov r14, rax

    ; cand = (shifted >> 1) & maskD -> rdi
    mov rdi, rbx
    shr rdi, 1
    and rdi, r14

.cand_loop:
    test rdi, rdi
    jz .pack_result
    tzcnt r14, rdi          ; r14 = sm1 (0-based)
    lea rsi, [r14 + 1]      ; rsi = s = sm1 + 1

    ; check bits 2*s, 3*s, 4*s, 5*s, 6*s in rbx (shifted)
    lea rax, [rsi + rsi]    ; 2*s
    bt rbx, rax
    jnc .next_cand
    add rax, rsi            ; 3*s
    bt rbx, rax
    jnc .next_cand
    add rax, rsi            ; 4*s
    bt rbx, rax
    jnc .next_cand
    add rax, rsi            ; 5*s
    bt rbx, rax
    jnc .next_cand
    add rax, rsi            ; 6*s
    bt rbx, rax
    jnc .next_cand

    ; all hit -> newBlocked |= (1 << sm1)
    bts r13, r14

.next_cand:
    blsr rdi, rdi           ; clear lowest set bit
    jmp .cand_loop

.pack_result:
    ; out = (shifted & maskRec) | (newBlocked << recBits)
    and rbx, r10
    mov rcx, r9
    shl r13, cl
    mov rax, rbx
    or rax, r13

    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret

.ret_blocked:
    mov rax, -1
    pop r14
    pop r13
    pop r12
    pop rdi
    pop rsi
    pop rbx
    ret
