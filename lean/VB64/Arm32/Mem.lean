import VB64.Spec

/-! Byte-addressed 32-bit memory for the ARMv7 model (TRUSTED definitions,
    the 32-bit counterparts of `VB64.Mem`). -/

namespace VB64.Arm32

abbrev Mem32 := BitVec 32 → Byte

def Mem32.read (m : Mem32) (a : BitVec 32) (n : Nat) : List Byte :=
  List.ofFn (n := n) fun i => m (a + BitVec.ofNat 32 i.val)

def Mem32.write (m : Mem32) (a : BitVec 32) (l : List Byte) : Mem32 :=
  fun x => if h : (x - a).toNat < l.length then l[(x - a).toNat] else m x

end VB64.Arm32
