import VB64.Spec

/-! Byte-addressed memory shared by the ISA models (TRUSTED definitions). -/

namespace VB64

abbrev Mem := BitVec 64 → Byte

def Mem.read (m : Mem) (a : BitVec 64) (n : Nat) : List Byte :=
  List.ofFn (n := n) fun i => m (a + BitVec.ofNat 64 i.val)

def Mem.write (m : Mem) (a : BitVec 64) (l : List Byte) : Mem :=
  fun x => if h : (x - a).toNat < l.length then l[(x - a).toNat] else m x

/-- Little-endian bytes of a word. -/
def leBytes {w : Nat} (v : BitVec w) (n : Nat) : List Byte :=
  List.ofFn (n := n) fun i => v.extractLsb' (8 * i.val) 8

/-- Little-endian word from bytes. -/
def ofLeBytes (w : Nat) (l : List Byte) : BitVec w :=
  BitVec.ofNat w (l.foldr (fun b acc => b.toNat + 256 * acc) 0)

end VB64
