import VerifiedTalmud.Catalog

namespace Talmud.ShemaGestures
open Catalog
set_option autoImplicit false

def gesture (p : Person) (f g : Prop) := p=«rav» ∧ (g → ¬f)

theorem identify (f : Prop) : gesture «rav» f True ∧ gesture «rav» f False ↔ ¬f := by
  unfold gesture at *
  grind

theorem silence (f g : Prop) (x : gesture «rav» f g) (y : gesture «rav» (¬f) g) : ¬g ∧ gesture «rav» True False := by
  unfold gesture at *
  grind

end Talmud.ShemaGestures
