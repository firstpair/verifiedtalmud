import VerifiedTalmud.Catalog

namespace Talmud.DoubtSanctity
open Catalog
set_option autoImplicit false

def doubt (p : Person) (t d a : Prop) := p=«rav-chisda» ∧ (t → d) ∧ (d → a)

theorem chain (t d a : Prop) (h : doubt «rav-chisda» t d a) : (t → a) ∧ (¬a → ¬t) := by
  unfold doubt at *
  grind

theorem other (t : Prop) : doubt «rav-chisda» t True True ∧ doubt «rav-chisda» t False False ↔ ¬t := by
  unfold doubt at *
  grind

end Talmud.DoubtSanctity
