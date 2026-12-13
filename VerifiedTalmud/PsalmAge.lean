import VerifiedTalmud.Catalog

namespace Talmud.PsalmAge
open Catalog
set_option autoImplicit false

def speaker (p : Person) (g d a : Prop) := p=«rabbi-yonatan» ∧ ((g ∨ d ∨ a) ∧ ¬g ∧ ¬d)

theorem eliminate (g d a : Prop) (h : speaker «rabbi-yonatan» g d a) : a ∧ ¬(g ∨ d) := by
  unfold speaker at *
  grind

theorem necessity (g d : Prop) (a : g ∨ d) : ¬speaker «rabbi-yonatan» g d True ∧ ¬speaker «rabbi-yonatan» g d False := by
  unfold speaker at *
  grind

end Talmud.PsalmAge
