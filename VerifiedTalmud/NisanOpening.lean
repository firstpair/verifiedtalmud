import VerifiedTalmud.Catalog

namespace Talmud.NisanOpening
open Catalog
set_option autoImplicit false

def reading (p : Person) (d : Nat) (m f : Prop) := p=«rav-chisda» ∧ ((m ↔ 1≤d) ∧ (f ↔ 15≤d))

theorem gap (d : Nat) (m f : Prop) (h : reading «rav-chisda» d m f) : (m ∧ ¬f) ↔ 1≤d ∧ d≤14 := by
  unfold reading at *
  grind

theorem switchDay (d : Nat) (m n : Prop) (h : reading «rav-chisda» d m False) (k : reading «rav-chisda» (d+1) n True) : d=14 ∧ m ∧ n := by
  unfold reading at *
  grind

end Talmud.NisanOpening
