import VerifiedTalmud.Catalog

namespace Talmud.SonsProvision
open Catalog

/- SOURCE: Bava Kamma 89b:8–10.
MODELING: Rava reads the preserved entitlement as the sons' provision. Compare the two pressured sales in the explanation, without extending this to waiver. -/

def sonsProvision (p : Person) (husband : Prop) (stranger : Prop) (pressure : Prop) := p=rava ∧ (pressure ∧ (husband ∨ stranger))

theorem criterion (pressure : Prop) : sonsProvision rava True False pressure ↔ sonsProvision rava False True pressure := by
  unfold sonsProvision at *
  grind

theorem consequence (husband : Prop) (stranger : Prop) : sonsProvision rava husband stranger True ∧ ¬sonsProvision rava husband stranger False ↔ husband ∨ stranger := by
  unfold sonsProvision at *
  grind

end Talmud.SonsProvision
