import VerifiedTalmud.Catalog

namespace Talmud.MidlifeEvidence
open Catalog
set_option autoImplicit false

def ageCase (p : Person) (a s : Prop) := p=«rav» ∧ (a ∧ s)

theorem defect (a s : Prop) (k : a) : ¬ageCase «rav» a s ↔ ¬s := by
  unfold ageCase at *
  grind

theorem evidence (a s : Prop) (x : ageCase «rav» a s) : ¬ageCase «rav» a (¬s) ∧ ¬ageCase «rav» (¬a) s := by
  unfold ageCase at *
  grind

end Talmud.MidlifeEvidence
