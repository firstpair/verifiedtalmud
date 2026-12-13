import VerifiedTalmud.Catalog

namespace Talmud.SignatureScreen
open Catalog

/- SOURCE: Kiddushin 76b:13.
MODELING: Yose’s inference presupposes successful screening before signature, not merely the fact that inquiries took place. -/

def process (p : Person) (signed : Prop) (checked : Prop) (passed : Prop) := p=«rabbi-yose-b-chalafta» ∧ (signed → checked) ∧ (checked → passed)

theorem recoveredQualification (signed : Prop) (checked : Prop) (passed : Prop) : process «rabbi-yose-b-chalafta» signed checked passed → ¬passed → ¬signed := by
  unfold process at *
  grind

theorem insufficientInquiry (signed : Prop) (checked : Prop) (passed : Prop) : signed → checked → ¬passed → (signed → checked) ∧ ¬process «rabbi-yose-b-chalafta» signed checked passed := by
  unfold process at *
  grind

end Talmud.SignatureScreen
