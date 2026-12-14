import VerifiedTalmud.Catalog

namespace Talmud.ConsumptionWording
open Catalog
set_option autoImplicit false

def objection (p : Person) (r w n f : Prop) := p=«rav-yosef-b-chiyya» ∧ ((r → w) ∧ ¬w ∧ (n → ¬f) ∧ (¬n → f))

theorem wording (r w n f : Prop) (x : objection «rav-yosef-b-chiyya» r w n f) : ¬r ∧ (f ↔ ¬n) := by
  unfold objection at *
  grind

theorem distance (r w n f a b : Prop) (x : objection «rav-yosef-b-chiyya» r w n f) (y : objection «rav-yosef-b-chiyya» r w a b) (k : ¬f) (j : b) : n ∧ ¬a ∧ ¬r := by
  unfold objection at *
  grind

end Talmud.ConsumptionWording
