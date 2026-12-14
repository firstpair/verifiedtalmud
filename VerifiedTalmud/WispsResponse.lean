import VerifiedTalmud.Catalog

namespace Talmud.WispsResponse
open Catalog

/- SOURCE: Yevamot 80b:8.
MODELING: Test the proposed inference to Huna’s all-signs view only in the assumed absence of a beard. Further denotes the request for further evidence about Nahman, not a diagnosis. -/

def inference (p : Person) (wisps : Prop) (allRule : Prop) (further : Prop) := p=«rav-huna» ∧ (¬wisps → further → allRule)

def caseData (p : Person) (wisps : Prop) (further : Prop) := p=«rav-nachman-b-yaakov» ∧ wisps ∧ further

theorem underdetermination (wisps : Prop) (further : Prop) : caseData «rav-nachman-b-yaakov» wisps further → inference «rav-huna» wisps True further ∧ inference «rav-huna» wisps False further := by
  unfold inference caseData at *
  grind

theorem necessityOfQualification (wisps : Prop) (allRule : Prop) (further : Prop) : further → ¬allRule → (inference «rav-huna» wisps allRule further ↔ wisps) := by
  unfold inference at *
  grind

end Talmud.WispsResponse
