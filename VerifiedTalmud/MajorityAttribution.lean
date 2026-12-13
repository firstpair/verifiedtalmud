import VerifiedTalmud.Catalog

namespace Talmud.MajorityAttribution
open Catalog

/- SOURCE: Chullin 19a:12–13.
MODELING: Rav Yosef’s challenge to inferring consensus from the majority rule. Assume the rule is taught by at least one of the two positions. -/

def citation (yose : Prop) (sages : Prop) := yose ∨ sages

def alternative (p : Person) (yose : Prop) (sages : Prop) := p=«rav-yosef-b-chiyya» ∧ yose ∧ ¬sages

theorem countermodelToConsensus (yose : Prop) (sages : Prop) : alternative «rav-yosef-b-chiyya» yose sages → citation yose sages ∧ ¬(yose ∧ sages) := by
  unfold citation alternative at *
  grind

theorem necessaryExclusion (yose : Prop) (sages : Prop) : yose → ((yose ∧ sages) ↔ ¬alternative «rav-yosef-b-chiyya» yose sages) := by
  unfold alternative at *
  grind

end Talmud.MajorityAttribution
