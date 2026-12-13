import VerifiedTalmud.Catalog

namespace Talmud.MajorityAttributionReading
open Catalog

/- SOURCE: Chullin 19a:16–17.
MODELING: Use Hisda’s authorship objection. Suppose the anonymous majority teaching can be explained by either party and records an endorsement. This does not identify the author. -/

def possibilities (p : Person) (yose : Prop) (sages : Prop) (citation : Prop) := p=«rav-chisda» ∧ (citation ↔ yose ∨ sages)

def exclusive (p : Person) (yose : Prop) (sages : Prop) := p=«rabbi-yose-b-yehudah» ∧ yose ∧ ¬sages

theorem consensusGap (yose : Prop) (sages : Prop) (citation : Prop) : possibilities «rav-chisda» yose sages citation → ¬sages → (citation ↔ exclusive «rabbi-yose-b-yehudah» yose sages) := by
  unfold possibilities exclusive at *
  grind

theorem forcedSecondParty (yose : Prop) (sages : Prop) (citation : Prop) : possibilities «rav-chisda» yose sages citation → ¬yose → (citation ↔ sages) := by
  unfold possibilities at *
  grind

end Talmud.MajorityAttributionReading
