import VerifiedTalmud.Catalog

namespace Talmud.MistreatmentWarnings
open Catalog
set_option autoImplicit false

def care (p : Person) (t w : Prop) := p=«rav» ∧ (t ∨ w)

theorem extra (t w : Prop) : (care «rav» t w ∧ ¬t ↔ w ∧ ¬t) ∧ (t → care «rav» t w) := by
  unfold care at *
  grind

theorem coverage (t : Prop) : care «rav» t True ∧ (care «rav» t False ↔ t) := by
  unfold care at *
  grind

end Talmud.MistreatmentWarnings
