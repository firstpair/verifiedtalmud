import VerifiedTalmud.Catalog

namespace Talmud.SilenceAtCourt
open Catalog

/- SOURCE: Yoma 73a:14.
MODELING: Pappa's objection assumes a disagreement would be voiced in the absence of the specified deference. Compare the two proposed reports without inferring agreement from silence in general. -/

def expectation (p : Person) (deference : Prop) (disagreement : Prop) (spoke : Prop) := p=«rav-pappa» ∧ (disagreement ∧ ¬deference → spoke)

theorem conditionForSilence (deference : Prop) (disagreement : Prop) (spoke : Prop) : disagreement → ¬spoke → (expectation «rav-pappa» deference disagreement spoke ↔ deference) := by
  unfold expectation at *
  grind

theorem indeterminateAgreement (deference : Prop) : deference → expectation «rav-pappa» deference True False ∧ expectation «rav-pappa» deference False False := by
  unfold expectation at *
  grind

end Talmud.SilenceAtCourt
