import VerifiedTalmud.Catalog

namespace Talmud.ExpertOrPermanent
open Catalog

/- SOURCE: Bekhorot 25b:9–10.
MODELING: Compare the objection's reading of investigation as a test of permanence and Rava's reading as prior expert permission. No implication between facts is assumed. -/

def proposal (permanent : Prop) (passes : Prop) := passes ↔ permanent

def reply (p : Person) (authorized : Prop) (passes : Prop) := p=rava ∧ (passes ↔ authorized)

theorem commonDecision (permanent : Prop) (authorized : Prop) (passes : Prop) : reply rava authorized passes → (proposal permanent passes ↔ (permanent ↔ authorized)) := by
  unfold proposal reply at *
  grind

theorem unlicensedPermanence (permanent : Prop) (authorized : Prop) (passes : Prop) : proposal permanent passes → passes → ¬reply rava authorized passes → permanent ∧ ¬authorized := by
  unfold proposal reply at *
  grind

end Talmud.ExpertOrPermanent
