import VerifiedTalmud.Catalog

namespace Talmud.DyerPenalty
open Catalog
set_option autoImplicit false

def recovery (p : Person) (w g r : Nat) (a : Prop) := p=«rabbi-meir» ∧ ((a → r=w+g) ∧ (¬a → r=w))

theorem reject (w g r : Nat) (a : Prop) (x : recovery «rabbi-meir» w g r a) (h : g>0) : (r=w ↔ ¬a) := by
  unfold recovery at *
  grind

theorem zero (w : Nat) : recovery «rabbi-meir» w 0 w True ∧ recovery «rabbi-meir» w 0 w False := by
  unfold recovery at *
  grind

end Talmud.DyerPenalty
