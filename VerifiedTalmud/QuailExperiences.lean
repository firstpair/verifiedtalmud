import VerifiedTalmud.Catalog

namespace Talmud.QuailExperiences
open Catalog

/- SOURCE: Yoma 75b:8.
MODELING: Test Rava’s inference about Rav Hisda’s death from an interruption in the quail deliveries. A causal premise is needed to make this deductive. No historical inference follows from the interruption alone. -/

def observation (p : Person) (delivery : Prop) := p=rava ∧ ¬delivery

def expectation (p : Person) (delivery : Prop) (alive : Prop) (otherCause : Prop) := p=«rav-chisda» ∧ (alive ∧ ¬otherCause → delivery)

theorem restrictedInference (delivery : Prop) (alive : Prop) (otherCause : Prop) : observation rava delivery → expectation «rav-chisda» delivery alive otherCause → ¬alive ∨ otherCause := by
  unfold observation expectation at *
  grind

theorem counterexample (delivery : Prop) (otherCause : Prop) : observation rava delivery → otherCause → expectation «rav-chisda» delivery True otherCause ∧ expectation «rav-chisda» delivery False otherCause := by
  unfold observation expectation at *
  grind

end Talmud.QuailExperiences
