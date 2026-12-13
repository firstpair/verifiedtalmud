import VerifiedTalmud.Catalog

namespace Talmud.FestivalFifteenth
open Catalog

/- SOURCE: Sukkah 28b:2–3.
MODELING: Rava explains the needed tradition as blocking an analogy from the fifteenth of Passover. Test the inference for women alone and leave the distinct reading on converts untouched. -/

def inference (p : Person) (source : Prop) (analogy : Prop) (exceptionRule : Prop) := p=rava ∧ (source ∧ analogy ∧ ¬exceptionRule)

theorem criterion (source : Prop) (analogy : Prop) (exceptionRule : Prop) : inference rava source analogy False ∧ ¬inference rava source analogy exceptionRule ↔ source ∧ analogy ∧ exceptionRule := by
  unfold inference at *
  grind

theorem consequence (source : Prop) (analogy : Prop) (exceptionRule : Prop) (h : source ∧ ¬exceptionRule) : inference rava source analogy exceptionRule ↔ analogy := by
  unfold inference at *
  grind

end Talmud.FestivalFifteenth
