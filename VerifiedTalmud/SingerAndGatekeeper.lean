import VerifiedTalmud.Catalog

namespace Talmud.SingerAndGatekeeper
open Catalog
set_option autoImplicit false

def objection (p : Person) (s g a : Prop) := p=«rabbi-yohanan-b-gudgada» ∧ ((a ↔ s ∨ g))

theorem underdetermined (s g : Prop) (h : objection «rabbi-yohanan-b-gudgada» s g True) : (¬s → g) ∧ (¬g → s) := by
  unfold objection at *
  grind

theorem observation (s : Prop) : (objection «rabbi-yohanan-b-gudgada» s True True ∧ ¬objection «rabbi-yohanan-b-gudgada» s False False ↔ s) ∧ objection «rabbi-yohanan-b-gudgada» False True True := by
  unfold objection at *
  grind

end Talmud.SingerAndGatekeeper
