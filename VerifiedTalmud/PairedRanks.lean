import VerifiedTalmud.Catalog

namespace Talmud.PairedRanks
open Catalog
set_option autoImplicit false

/- Encode the four categories by zero-based positions in the
   anonymous order. The other ranking swaps adjacent pairs. -/
def reorder (p : Person) (k : Nat) :=
  if p = «shimon-bar-yochai» then 2*(k/2) + (1-k%2) else k

theorem inversion (a b : Nat) (h : a<b) (k : b<4) :
    reorder «shimon-bar-yochai» b < reorder «shimon-bar-yochai» a ↔ a/2=b/2 := by
  simp [reorder]
  omega

theorem involution (i : Nat) (_h : i<4) :
    reorder «shimon-bar-yochai» (reorder «shimon-bar-yochai» i) = i ∧ reorder «shimon-bar-yochai» i ≠ i := by
  simp [reorder]
  omega

end Talmud.PairedRanks
