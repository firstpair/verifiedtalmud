import VerifiedTalmud.Catalog

namespace Talmud.DelayedSummons
open Catalog
set_option autoImplicit false

def notice (p : Person) (d : Nat) (a w : Prop) := p=«rav-chisda» ∧ ((a → (w ↔ 3≤d)) ∧ (¬a → (w ↔ 1≤d)))

theorem dispute (d : Nat) : (notice «rav-chisda» d True False ∧ notice «rav-chisda» d False True) ↔ d=1 ∨ d=2 := by
  unfold notice at *
  grind

theorem cycles (d k : Nat) (a : Prop) (x : notice «rav-chisda» d a True) : notice «rav-chisda» (d+k) a True ∧ (d<3 → ¬a) := by
  unfold notice at *
  grind

end Talmud.DelayedSummons
