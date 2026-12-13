import VerifiedTalmud.Catalog

namespace Talmud.ExcessRates
open Catalog
set_option autoImplicit false

/- Units doubled so the half-rate remains exact. -/
def due (p : Person) (oxLoss humanLoss : Nat) :=
  if p = «rabbi-akiva» then 2*(humanLoss-oxLoss) else humanLoss-oxLoss

theorem difference (x : Person) (other : x ≠ «rabbi-akiva») (a b : Nat) :
    due «rabbi-akiva» a b - due x a b = b-a := by
  simp [due,other]
  omega

theorem offset (a b k : Nat) :
    due «rabbi-akiva» (a+k) (b+k) = due «rabbi-akiva» a b ∧ (due «rabbi-akiva» a b = 0 ↔ b ≤ a) := by
  simp [due] <;> omega

end Talmud.ExcessRates
