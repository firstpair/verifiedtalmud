import VerifiedTalmud.Catalog

namespace Talmud.SurplusOfferingProceeds
open Catalog
set_option autoImplicit false

def account (p : Person) (s b d g : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (s ∧ ¬b ∧ (d ∧ ¬g → b))

theorem inference (s b d g : Prop) (x : account «rabbi-yehoshua-b-hananyah» s b d g) : s ∧ (d → g) := by
  unfold account at *
  grind

theorem premise : account «rabbi-yehoshua-b-hananyah» True False False False ∧ ¬account «rabbi-yehoshua-b-hananyah» True False True False := by
  unfold account at *
  grind

end Talmud.SurplusOfferingProceeds
