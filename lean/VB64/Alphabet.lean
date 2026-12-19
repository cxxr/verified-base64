import VB64.Spec

/-! The two chars in which the alphabets differ, as constants for the kernels
    (untrusted: the proofs check every kernel against `alphabet`). -/

namespace VB64

variable [A : Alphabet]

/-- The char for sextet 62. -/
def char62 : Nat := match A with | .std => 43 | .url => 45
/-- The char for sextet 63. -/
def char63 : Nat := match A with | .std => 47 | .url => 95

/-- The alphabet as runs of consecutive chars: first, last, sextet of the first. -/
def runs : List (Nat × Nat × Nat) :=
  [(65, 90, 0), (97, 122, 26), (48, 57, 52), (char62, char62, 62), (char63, char63, 63)]

end VB64
