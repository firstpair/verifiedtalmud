import VerifiedTalmud.Catalog

namespace Talmud.OpeningBlessingInference
open Catalog
set_option autoImplicit false

def opening (p : Person) (f e : Prop) := p=«rav» ∧ (f ∨ e)

theorem early (f e : Prop) (h : opening «rav» f e) (k : ¬e) : f ∧ ¬opening «rav» False e := by
  unfold opening at *
  grind

theorem late (f : Prop) : opening «rav» f True ∧ opening «rav» (¬f) True := by
  unfold opening at *
  grind

end Talmud.OpeningBlessingInference
