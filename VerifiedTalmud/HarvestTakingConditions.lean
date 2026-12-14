import VerifiedTalmud.Catalog

namespace Talmud.HarvestTakingConditions
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (t s f : Prop) := p=«rav-nachman-b-yaakov» ∧ (t ∧ s ∧ f)

theorem narrow (t s f : Prop) (x : t) : (¬exceptional «rav-nachman-b-yaakov» t s f ↔ ¬s ∨ ¬f) := by
  unfold exceptional at *
  grind

theorem amount : ¬exceptional «rav-nachman-b-yaakov» True True False ∧ ¬exceptional «rav-nachman-b-yaakov» True False True ∧ exceptional «rav-nachman-b-yaakov» True True True := by
  unfold exceptional at *
  grind

end Talmud.HarvestTakingConditions
