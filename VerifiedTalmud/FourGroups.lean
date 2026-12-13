import VerifiedTalmud.Catalog

namespace Talmud.FourGroups
open Catalog
set_option autoImplicit false

def excluded (p : Person) (c l f s : Prop) := p=«rav-chisda» ∧ (c ∨ l ∨ f ∨ s)

theorem last (c l f s : Prop) (x : excluded «rav-chisda» c l f s) (h : ¬c ∧ ¬l ∧ ¬f) : s ∧ ¬excluded «rav-chisda» c l f False := by
  unfold excluded at *
  grind

theorem overlap (c l f s : Prop) : (excluded «rav-chisda» c l f s ∧ ¬excluded «rav-chisda» False l f s) ↔ c ∧ ¬l ∧ ¬f ∧ ¬s := by
  unfold excluded at *
  grind

end Talmud.FourGroups
