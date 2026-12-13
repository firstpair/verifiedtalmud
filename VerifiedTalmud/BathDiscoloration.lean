import VerifiedTalmud.Catalog

namespace Talmud.BathDiscoloration
open Catalog
set_option autoImplicit false

def defect (p : Person) (m c : Prop) := p=«rav-pappa» ∧ (¬m ∧ c)

theorem marginal (m c : Prop) : (defect «rav-pappa» m c ∧ ¬defect «rav-pappa» (¬m) c) ↔ c ∧ ¬m := by
  unfold defect at *
  grind

theorem diagnose (m c : Prop) (h : ¬defect «rav-pappa» m c) (t : c ∨ ¬m) : (m ↔ c) := by
  unfold defect at *
  grind

end Talmud.BathDiscoloration
