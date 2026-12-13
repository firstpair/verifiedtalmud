import VerifiedTalmud.Catalog

namespace Talmud.ShoeRecognition
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (k t : Prop) := p=«rava» ∧ ¬k ∨ p=«rav-ashi» ∧ ¬k ∧ ¬t

theorem difference (k t : Prop) : (exceptional «rava» k t ∧ ¬exceptional «rav-ashi» k t) ↔ ¬k ∧ t := by
  have distinct : «rava» ≠ «rav-ashi» := by decide
  unfold exceptional at *
  grind

theorem substitutes (k t : Prop) : (¬exceptional «rav-ashi» k t ↔ k ∨ t) ∧ (¬exceptional «rava» k t → ¬exceptional «rav-ashi» k t) := by
  have distinct : «rava» ≠ «rav-ashi» := by decide
  unfold exceptional at *
  grind

end Talmud.ShoeRecognition
