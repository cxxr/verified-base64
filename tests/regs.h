/* call_with_regs loads the registers that a callee must preserve from `before`,
   calls fn(dst, src, n) and stores the same registers in `after`. */
#ifndef REGS_H
#define REGS_H
#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32) && defined(__x86_64__)
/* xmm6-xmm15, rdi, rsi. The 32 bytes are the home space that Windows calls
   require. rbx and r12-r15 are preserved too, but the call itself uses them. */
enum { SAVED_REGS = 22 };
static void call_with_regs(void *fn, uint8_t *dst, const uint8_t *src, size_t n,
                           const size_t *before, size_t *after) {
  register const size_t *in __asm__("r12") = before;
  register size_t *out __asm__("r13") = after;
  register void *target __asm__("r14") = fn;
  register size_t len __asm__("r8") = n;
  __asm__ volatile(
    "movdqu 0(%[in]), %%xmm6\n\t"    "movdqu 16(%[in]), %%xmm7\n\t"
    "movdqu 32(%[in]), %%xmm8\n\t"   "movdqu 48(%[in]), %%xmm9\n\t"
    "movdqu 64(%[in]), %%xmm10\n\t"  "movdqu 80(%[in]), %%xmm11\n\t"
    "movdqu 96(%[in]), %%xmm12\n\t"  "movdqu 112(%[in]), %%xmm13\n\t"
    "movdqu 128(%[in]), %%xmm14\n\t" "movdqu 144(%[in]), %%xmm15\n\t"
    "movq 160(%[in]), %%rdi\n\t"     "movq 168(%[in]), %%rsi\n\t"
    "movq %%rsp, %%rbx\n\t"
    "andq $-16, %%rsp\n\t"
    "subq $32, %%rsp\n\t"
    "callq *%[target]\n\t"
    "movq %%rbx, %%rsp\n\t"
    "movdqu %%xmm6, 0(%[out])\n\t"    "movdqu %%xmm7, 16(%[out])\n\t"
    "movdqu %%xmm8, 32(%[out])\n\t"   "movdqu %%xmm9, 48(%[out])\n\t"
    "movdqu %%xmm10, 64(%[out])\n\t"  "movdqu %%xmm11, 80(%[out])\n\t"
    "movdqu %%xmm12, 96(%[out])\n\t"  "movdqu %%xmm13, 112(%[out])\n\t"
    "movdqu %%xmm14, 128(%[out])\n\t" "movdqu %%xmm15, 144(%[out])\n\t"
    "movq %%rdi, 160(%[out])\n\t"     "movq %%rsi, 168(%[out])"
    : "+c"(dst), "+d"(src), "+r"(len)
    : [in] "r"(in), [out] "r"(out), [target] "r"(target)
    : "rax", "rbx", "rdi", "rsi", "r9", "r10", "r11", "cc", "memory",
      "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8",
      "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
}

#else
#define QUOTE_(x) #x
#define QUOTE(x) QUOTE_(x)
#define FUNCTION(name) ".text\n.p2align 4\n.globl " QUOTE(__USER_LABEL_PREFIX__) name "\n" \
  QUOTE(__USER_LABEL_PREFIX__) name ":\n"
void call_with_regs(void *fn, uint8_t *dst, const uint8_t *src, size_t n,
                    const size_t *before, size_t *after);

#if defined(__aarch64__)
/* x19-x28 and the low halves of v8-v15. */
enum { SAVED_REGS = 18 };
#define EACH(op, base, at) \
  op " x19, x20, [" base ", #" at "]\n"    op " x21, x22, [" base ", #" at "+16]\n" \
  op " x23, x24, [" base ", #" at "+32]\n" op " x25, x26, [" base ", #" at "+48]\n" \
  op " x27, x28, [" base ", #" at "+64]\n" op " d8, d9, [" base ", #" at "+80]\n" \
  op " d10, d11, [" base ", #" at "+96]\n" op " d12, d13, [" base ", #" at "+112]\n" \
  op " d14, d15, [" base ", #" at "+128]\n"
__asm__(FUNCTION("call_with_regs")
  "stp x29, x30, [sp, #-176]!\n" "mov x29, sp\n" "str x5, [sp, #160]\n"
  EACH("stp", "sp", "16")
  "mov x9, x0\n" "mov x0, x1\n" "mov x1, x2\n" "mov x2, x3\n"
  EACH("ldp", "x4", "0")
  "blr x9\n" "ldr x9, [sp, #160]\n"
  EACH("stp", "x9", "0")
  EACH("ldp", "sp", "16")
  "ldp x29, x30, [sp], #176\n" "ret\n");

#elif defined(__x86_64__)
enum { SAVED_REGS = 6 };
__asm__(FUNCTION("call_with_regs")
  "push %rbx\n" "push %rbp\n" "push %r12\n" "push %r13\n" "push %r14\n" "push %r15\n" "push %r9\n"
  "mov %rdi, %rax\n" "mov %rsi, %rdi\n" "mov %rdx, %rsi\n" "mov %rcx, %rdx\n"
  "mov (%r8), %rbx\n" "mov 8(%r8), %rbp\n" "mov 16(%r8), %r12\n"
  "mov 24(%r8), %r13\n" "mov 32(%r8), %r14\n" "mov 40(%r8), %r15\n"
  "call *%rax\n" "pop %r9\n"
  "mov %rbx, (%r9)\n" "mov %rbp, 8(%r9)\n" "mov %r12, 16(%r9)\n"
  "mov %r13, 24(%r9)\n" "mov %r14, 32(%r9)\n" "mov %r15, 40(%r9)\n"
  "pop %r15\n" "pop %r14\n" "pop %r13\n" "pop %r12\n" "pop %rbp\n" "pop %rbx\n" "ret\n");

#elif defined(__i386__)
enum { SAVED_REGS = 4 };
__asm__(FUNCTION("call_with_regs")
  "push %ebx\n" "push %esi\n" "push %edi\n" "push %ebp\n" "sub $12, %esp\n"
  "mov 36(%esp), %ecx\n" "mov %ecx, (%esp)\n" "mov 40(%esp), %ecx\n" "mov %ecx, 4(%esp)\n"
  "mov 44(%esp), %ecx\n" "mov %ecx, 8(%esp)\n" "mov 32(%esp), %eax\n" "mov 48(%esp), %edx\n"
  "mov (%edx), %ebx\n" "mov 4(%edx), %esi\n" "mov 8(%edx), %edi\n" "mov 12(%edx), %ebp\n"
  "call *%eax\n" "mov 52(%esp), %edx\n"
  "mov %ebx, (%edx)\n" "mov %esi, 4(%edx)\n" "mov %edi, 8(%edx)\n" "mov %ebp, 12(%edx)\n"
  "add $12, %esp\n" "pop %ebp\n" "pop %edi\n" "pop %esi\n" "pop %ebx\n" "ret\n");

#elif defined(__arm__)
/* r4-r11 and d8-d15. */
enum { SAVED_REGS = 24 };
__asm__(".syntax unified\n.arm\n.fpu neon\n.type call_with_regs, %function\n" FUNCTION("call_with_regs")
  "push {r4-r11, lr}\n" "vpush {d8-d15}\n" "sub sp, #4\n"
  "mov ip, r0\n" "mov r0, r1\n" "mov r1, r2\n" "mov r2, r3\n" "ldr r3, [sp, #104]\n"
  "ldm r3!, {r4-r11}\n" "vldm r3, {d8-d15}\n"
  "blx ip\n" "ldr r3, [sp, #108]\n"
  "stm r3!, {r4-r11}\n" "vstm r3, {d8-d15}\n"
  "add sp, #4\n" "vpop {d8-d15}\n" "pop {r4-r11, pc}\n");
#endif
#endif
#endif
