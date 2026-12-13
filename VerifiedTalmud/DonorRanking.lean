import VerifiedTalmud.Catalog

namespace Talmud.DonorRanking
open Catalog
set_option autoImplicit false

def gifts (p : Person) (g o : Nat) (f : Prop) := p=«rabbi-akiva» ∧ (g<o ∧ f)

theorem order (g o : Nat) (f : Prop) (x : gifts «rabbi-akiva» g o f) : ¬(f → o≤g) ∧ 0<o-g := by
  unfold gifts at *
  grind

theorem deficit (g o k : Nat) (f : Prop) (x : gifts «rabbi-akiva» g o f) : (gifts «rabbi-akiva» (g+k) o f ↔ k<o-g) ∧ ¬gifts «rabbi-akiva» o g f := by
  unfold gifts at *
  grind

end Talmud.DonorRanking
