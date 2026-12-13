import VerifiedTalmud.Catalog

namespace Talmud.ReversedReportsReading
open Catalog

/- SOURCE: Eruvin 8a:12.
MODELING: The two transmissions reverse both the Sages' verdict and Nahman's endorsement. Assume rejecting a verdict in a binary choice selects its opposite. -/

def versions (permissive : Prop) (follows : Prop) := (¬permissive ∧ follows) ∨ (permissive ∧ ¬follows)

def decision (p : Person) (permissive : Prop) (follows : Prop) (allowed : Prop) := p=«rav-nachman-b-yaakov» ∧ (allowed ↔ (permissive ↔ follows))

theorem invariantRuling (permissive : Prop) (follows : Prop) (allowed : Prop) : versions permissive follows → decision «rav-nachman-b-yaakov» permissive follows allowed → ¬allowed := by
  unfold versions decision at *
  grind

theorem reconstructingTransmission (permissive : Prop) (follows : Prop) (allowed : Prop) : decision «rav-nachman-b-yaakov» permissive follows allowed → (¬allowed ↔ versions permissive follows) := by
  unfold versions decision at *
  grind

end Talmud.ReversedReportsReading
