import VerifiedTalmud.Catalog

namespace Talmud.RampSalt
open Catalog
set_option autoImplicit false

def objection (p : Person) (b s : Prop) := p=«rav-aha-b-rava» ∧ (b ∨ (¬b ∧ s))

theorem escape (b s : Prop) : ¬ objection «rav-aha-b-rava» b s ↔ ¬b ∧ ¬s := by
  unfold objection at *
  grind

theorem uniform (s : Prop) : (objection «rav-aha-b-rava» True s ∧ objection «rav-aha-b-rava» False s) ↔ s := by
  unfold objection at *
  grind

end Talmud.RampSalt
