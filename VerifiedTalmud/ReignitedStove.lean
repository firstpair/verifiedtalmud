import VerifiedTalmud.Catalog

namespace Talmud.ReignitedStove
open Catalog
set_option autoImplicit false

def leaveOn (p : Person) (a w d u q : Prop) := p=«rabbi-oshaya» ∧ ((a ∧ w → u) ∧ (a ∧ d → q))

theorem joint (a w d : Prop) (h : w ∧ d) : (leaveOn «rabbi-oshaya» a w d False False ↔ ¬a) ∧ (a → ¬leaveOn «rabbi-oshaya» a w d True False ∧ ¬leaveOn «rabbi-oshaya» a w d False True) := by
  unfold leaveOn at *
  grind

theorem limit (a w d : Prop) (h : a) : (leaveOn «rabbi-oshaya» a w d True False ↔ ¬d) ∧ (leaveOn «rabbi-oshaya» a w d False True ↔ ¬w) := by
  unfold leaveOn at *
  grind

end Talmud.ReignitedStove
