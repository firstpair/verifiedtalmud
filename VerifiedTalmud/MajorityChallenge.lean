import VerifiedTalmud.Catalog

namespace Talmud.MajorityChallenge
open Catalog
set_option autoImplicit false

def majority (p : Person) (a b : Nat) := p=«rabbi-yaakov-b-acha» ∧ (1+b<2+a)

theorem tie (a b : Nat) : ¬majority «rabbi-yaakov-b-acha» a b ↔ a<b := by
  unfold majority at *
  grind

theorem reversal (a b : Nat) : (2+a<1+b ↔ a+2≤b) ∧ (¬majority «rabbi-yaakov-b-acha» a b ∧ ¬(2+a<1+b) ↔ b=a+1) := by
  unfold majority at *
  grind

end Talmud.MajorityChallenge
