import VerifiedTalmud.Catalog

namespace Talmud.SpottedHarvest
open Catalog
set_option autoImplicit false

def gifts (p : Person) (patches spiceFields : Nat) :=
  if p = «rabbi-akiva» then patches + 3*spiceFields else 0

theorem excess (n m : Nat) (h : n>0) :
    gifts «rabbi-akiva» n m - (1+3*m) = n-1 := by
  simp [gifts]
  omega

theorem reconstruct (n m a b : Nat) :
    gifts «rabbi-akiva» n m = gifts «rabbi-akiva» a b ∧ 1+3*m=1+3*b ↔ n=a ∧ m=b := by
  simp [gifts]
  omega

end Talmud.SpottedHarvest
