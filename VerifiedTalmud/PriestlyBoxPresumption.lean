import VerifiedTalmud.Catalog

namespace Talmud.PriestlyBoxPresumption
open Catalog
set_option autoImplicit false

def support (p : Person) (g b r : Prop) := p=«rav-nachman-b-yaakov» ∧ ((r ↔ g ∨ b))

theorem alternative (g b : Prop) : support «rav-nachman-b-yaakov» g b True ∧ ¬g ↔ ¬g ∧ b := by
  unfold support at *
  grind

theorem evidence (g b r : Prop) (h : support «rav-nachman-b-yaakov» g b r) (k : r) : (¬b → g) ∧ (¬g → b) := by
  unfold support at *
  grind

end Talmud.PriestlyBoxPresumption
