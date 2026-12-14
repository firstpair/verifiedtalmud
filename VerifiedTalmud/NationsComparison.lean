import VerifiedTalmud.Catalog

namespace Talmud.NationsComparison
open Catalog
set_option autoImplicit false

def imitated (p : Person) (g b x y : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((x ↔ ¬g) ∧ (y ↔ b))

theorem contrast (g b x y : Prop) (h : imitated «rabbi-yehoshua-b-levi» g b x y) (k : x ∧ y) : ¬(g ↔ b) ∧ (g → b) := by
  unfold imitated at *
  grind

theorem collapse (g b : Prop) : (imitated «rabbi-yehoshua-b-levi» g b True False ∨ imitated «rabbi-yehoshua-b-levi» g b False True) ↔ (g ↔ b) := by
  unfold imitated at *
  grind

end Talmud.NationsComparison
