import VerifiedTalmud.Catalog

namespace Talmud.ClaimPrices
open Catalog
set_option autoImplicit false

def claim (p : Person) (taken sued : Nat) :=
  if p = «rabbi-akiva» then sued else taken

theorem cancel (a b c d : Nat) :
    claim «rabbi-akiva» a b + claim «rabbi-akiva» c d = a+c ↔ b-a+(d-c) = a-b+(c-d) := by
  simp [claim]
  omega

theorem offset (x y k : Nat) (h : k>0) :
    claim «rabbi-akiva» x (x+k) + claim «rabbi-akiva» (y+k) y = x+(y+k) ∧
      claim «rabbi-akiva» x (x+k) ≠ x ∧ claim «rabbi-akiva» (y+k) y ≠ y+k := by
  simp [claim]
  omega

end Talmud.ClaimPrices
