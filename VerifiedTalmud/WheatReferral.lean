import VerifiedTalmud.Catalog

namespace Talmud.WheatReferral
open Catalog
set_option autoImplicit false

def analogy (p : Person) (f w l : Prop) := p=«rav-nachman-b-yaakov» ∧ (f ∧ (f → w) ∧ (w → l))

theorem bridge (f w l : Prop) (h : analogy «rav-nachman-b-yaakov» f w l) : w ∧ l := by
  unfold analogy at *
  grind

theorem notPenaltyOnly (f w l : Prop) (h : analogy «rav-nachman-b-yaakov» f w l) : ¬(l ∧ ¬w) := by
  unfold analogy at *
  grind

end Talmud.WheatReferral
