import VB64.Routines

/-!
# Operands that the hardware has

The instruction types allow operands that no real instruction has, such as a
shift by 64 or a table with a missing byte. There the model and the assembler
could disagree without anything else noticing. `encodable` admits only operands
whose printed instruction exists and does what `step` says. It holds for every
emitted routine.
-/

namespace VB64

/-- Every instruction and every branch condition of a program. -/
def Prog.all {I C : Type} (i : I → Bool) (c : C → Bool) : Prog I C → Bool
  | .block is => is.all i
  | .seq p q => p.all i c && q.all i c
  | .ite k p q => c k && p.all i c && q.all i c
  | .while k p => c k && p.all i c

namespace Arm

/-- Register 31 means `sp` or `xzr`, which the model does not have. -/
def gpr (r : Reg) : Bool := r != 31

def encodable : Instr → Bool
  | .movz d imm => gpr d && imm < 65536
  | .addi d n imm | .subi d n imm => gpr d && gpr n && imm < 4096
  | .add d n m | .sub d n m | .and d n m | .orr d n m | .bic d n m | .orn d n m =>
      gpr d && gpr n && gpr m
  | .lsli d n sh | .lsri d n sh | .asri d n sh => gpr d && gpr n && sh < 64
  | .andm d n k => gpr d && gpr n && 0 < k && k < 64
  | .ldrb t n off | .strb t n off => gpr t && gpr n && off < 4096
  | .strh t n off => gpr t && gpr n && off % 2 == 0 && off < 8192
  | .strw t n off => gpr t && gpr n && off % 4 == 0 && off < 16384
  | .vtable _ k bytes => bytes.length == 16 * k
  | .ld3 _ n | .ld4 _ n | .st3 _ n | .st4 _ n | .ldrq _ n | .strq _ n | .insw _ n => gpr n
  | .ushr _ _ sh => 0 < sh && sh ≤ 8
  | .shl _ _ sh => sh < 8
  | .umov d _ | .umovw d _ | .mrsDit d => gpr d
  | .movi .. | .vand .. | .vorr .. | .vsub .. | .tbl4 .. | .tbx4 .. | .umaxv .. | .ushl .. | .ditSet _ => true

def encodableCond : Cond → Bool
  | .geu r imm | .eqi r imm => gpr r && imm < 4096
  | .aligned4 r => gpr r

theorem routines_encodable : routines.all (fun r => r.2.all encodable encodableCond) = true := by decide +kernel

end Arm

namespace Arm32

/-- Not `sp` and not `pc`, which the model treats as ordinary registers. -/
def core (r : CReg) : Bool := r != 13 && r != 15

/-- Consecutive registers do not wrap past d31. -/
def run (t : DReg) (k : Nat) : Bool := 0 < k && t.val + k ≤ 32

def encodable : Instr → Bool
  | .addi d n imm | .subi d n imm | .rsbi d n imm => core d && core n && imm < 256
  | .add d n m | .sub d n m | .orr d n m => core d && core n && core m
  | .asri d n sh => core d && core n && 0 < sh && sh ≤ 32
  | .vtable t k bytes => run t k && bytes.length == 8 * k
  | .vld k t n | .vst k t n | .vldl k t n | .vstl k t n => run t k && k ≤ 4 && core n
  | .vshr _ _ sh => 0 < sh && sh ≤ 8
  | .vshl _ _ sh => sh < 8
  | .vtbl4 _ t _ | .vtbx4 _ t _ => run t 4
  | .vmovs d _ => core d
  | .vmovrr lo hi _ => core lo && core hi && lo != hi
  | .vmovi .. | .vand .. | .vorr .. | .vbic .. | .vsub .. | .vceq .. | .vtst .. => true

def encodableCond : Cond → Bool
  | .geu r imm | .eqi r imm => core r && imm < 256
  | .aligned4 r => core r

theorem routines_encodable : routines.all (fun r => r.2.all encodable encodableCond) = true := by decide +kernel

end Arm32

namespace X86

/-- Immediates and displacements are sign-extended from 32 bits. -/
def imm32 (n : Nat) : Bool := n < 2 ^ 31

def encodable : Instr → Bool
  | .addi _ imm | .subi _ imm | .andi _ imm => imm32 imm
  | .shli _ sh | .shri _ sh | .sari _ sh => sh < 64
  | .ldb _ _ off | .stb _ off _ | .loadu _ _ off | .storeu _ off _ | .storeq _ off _ | .stored _ off _
  | .vloadx _ _ off | .vinsert _ _ off | .vstore _ off _ | .vstoreq _ off _ | .vstored2 _ off _ => imm32 off
  | .xconst _ bytes | .vconst _ bytes => bytes.length == 16
  | .psrld _ sh | .psrldq _ sh | .v256 (.psrld sh) _ _ => sh < 256
  | .mov .. | .movi .. | .add .. | .sub .. | .and .. | .or .. | .xor .. | .not _ | .movq .. | .movdqa ..
  | .pshufb .. | .pand .. | .por .. | .pxor .. | .paddb .. | .psubusb .. | .pcmpeqb ..
  | .pcmpgtb .. | .pmulhuw .. | .pmullw .. | .pmaddubsw .. | .pmaddwd .. | .pmovmskb .. | .v256 ..
  | .vextract .. | .vzeroupper => true

def encodableCond : Cond → Bool
  | .geu _ imm | .eqi _ imm => imm32 imm
  | .aligned4 _ => true

theorem routines_encodable : routines.all (fun r => r.2.all encodable encodableCond) = true := by decide +kernel

end X86

namespace X86_32

def encodable : Instr → Bool
  | .addi _ imm | .subi _ imm | .andi _ imm => imm < 2 ^ 32
  | .shli _ sh | .shri _ sh | .sari _ sh => sh < 32
  | .ldb _ _ off | .ld32 _ _ off | .loadu _ _ off | .storeu _ off _ | .storeq _ off _ | .stored _ off _ =>
      off < 2 ^ 32
  -- Only eax, ecx, edx and ebx have a low byte register.
  | .stb _ off s => off < 2 ^ 32 && s.val < 4
  | .psrld _ sh | .psrldq _ sh => sh < 256
  | .mov .. | .movi .. | .add .. | .sub .. | .and .. | .or .. | .xor .. | .not _ | .neg _ | .push _ | .pushi _
  | .pop _ | .movdqa .. | .pshufb .. | .pand .. | .por .. | .pxor .. | .paddb .. | .psubusb .. | .pcmpeqb ..
  | .pcmpgtb .. | .pmulhuw .. | .pmullw .. | .pmaddubsw .. | .pmaddwd .. | .pmovmskb .. => true

def encodableCond : Cond → Bool
  | .geu _ imm | .eqi _ imm => imm < 2 ^ 32
  | .aligned4 _ => true

theorem routines_encodable : routines.all (fun r => r.2.all encodable encodableCond) = true := by decide +kernel

end X86_32

namespace Wasm

/-- WebAssembly takes shift counts modulo the lane width. -/
def encodable : Instr → Bool
  | .addi _ _ imm | .subi _ _ imm | .eqi _ _ imm => imm < 2 ^ 32
  | .shli _ _ sh | .shri _ _ sh | .wshl _ _ sh | .wshr _ _ sh => sh < 32
  | .vshr _ _ sh => sh < 8
  | .ldb _ _ off | .ld32 _ _ off | .stb _ off _ | .st16 _ off _ | .st32 _ off _ | .vload _ _ off
  | .vstore _ off _ | .vstore64 _ off _ | .vstore32 _ off _ => off < 2 ^ 32
  | .vconst _ bytes => bytes.length == 16
  | .mov .. | .movi .. | .andi .. | .ori .. | .add .. | .sub .. | .and .. | .or .. | .nez .. | .swizzle ..
  | .vand .. | .vor .. | .vadd .. | .vsubs .. | .veq .. | .vlt .. | .vins .. | .vext .. | .vany .. => true

def encodableCond : Cond → Bool
  | .geu _ imm | .eqi _ imm => imm < 2 ^ 32
  | .aligned4 _ => true

theorem routines_encodable :
    modules.all (fun m => m.2.all fun r => r.2.all encodable encodableCond) = true := by decide +kernel

end Wasm
end VB64
