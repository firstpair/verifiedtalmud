import VerifiedTalmud.Catalog

namespace Talmud.PressedDateBoxes
open Catalog
set_option autoImplicit false

def box (p : Person) (d a : Prop) := p=«rav-chisda» ∧ ((d → a) ∧ (¬d → ¬a))

theorem divergence (d e a b : Prop) (x : box «rav-chisda» d a) (y : box «rav-chisda» e b) : (¬(a ↔ b) ↔ ¬(d ↔ e)) := by
  unfold box at *
  grind

theorem uniform (d e : Prop) (x : box «rav-chisda» d True) (a : box «rav-chisda» e False) : d ∧ ¬e ∧ ¬∃ u, box «rav-chisda» d u ∧ box «rav-chisda» e u := by
  unfold box at *
  by_cases h : e <;> grind

end Talmud.PressedDateBoxes
