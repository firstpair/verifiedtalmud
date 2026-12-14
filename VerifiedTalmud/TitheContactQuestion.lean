import VerifiedTalmud.Catalog

namespace Talmud.TitheContactQuestion
open Catalog

/- SOURCE: Chullin 33b:2–3.
MODELING: Flags denote disagreements over the three distinct cases. Test Shimi's proposed restriction to eating tithe against the broader evidentiary inference. -/

def alternative (p : Person) (eat : Prop) (touch : Prop) (ordinary : Prop) := p=«rav-shimi-b-ashi» ∧ eat ∧ ¬touch ∧ ¬ordinary

def evidence (eat : Prop) (touch : Prop) := eat ∨ touch

theorem counterexample (eat : Prop) (touch : Prop) (ordinary : Prop) : alternative «rav-shimi-b-ashi» eat touch ordinary → evidence eat touch ∧ ¬(evidence eat touch → touch) := by
  unfold alternative evidence at *
  grind

theorem furtherPremise (eat : Prop) (touch : Prop) (ordinary : Prop) : ¬ordinary → evidence eat touch → (¬touch ↔ alternative «rav-shimi-b-ashi» eat touch ordinary) := by
  unfold alternative evidence at *
  grind

end Talmud.TitheContactQuestion
