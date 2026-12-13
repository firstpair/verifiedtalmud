import VerifiedTalmud.Catalog

namespace Talmud.AttachedHairEvidence
open Catalog

/- SOURCE: Arakhin 7b:6–8.
MODELING: Separate Rava's hanging-wig question from the attached case. The latter implication is limited to absence of instructions. -/

def question (p : Person) (attached : Prop) := p=rava ∧ ¬attached

def caseRule (attached : Prop) (instruction : Prop) (forbidden : Prop) := attached ∧ ¬instruction → forbidden

theorem openQuestion (attached : Prop) (instruction : Prop) : question rava attached → caseRule attached instruction True ∧ caseRule attached instruction False := by
  unfold question caseRule at *
  grind

theorem negativeEvidence (attached : Prop) (instruction : Prop) (forbidden : Prop) : caseRule attached instruction forbidden → ¬instruction → ¬forbidden → question rava attached := by
  unfold question caseRule at *
  grind

end Talmud.AttachedHairEvidence
