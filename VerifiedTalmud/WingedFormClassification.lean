import VerifiedTalmud.Catalog

namespace Talmud.WingedFormClassification
open Catalog

/- SOURCE: Niddah 24b:10.
MODELING: Stay within the described likeness. Compare Shmuel's birth status with the classification in Rabbi Yose's report from Simoni. Assume the childbirth consequence follows from recognition as offspring. -/

def report (p : Person) (winged : Prop) (birth : Prop) := p=«rabbi-yose-b-chalafta» ∧ winged ∧ birth

def ruling (p : Person) (status : Prop) := p=«shmuel-(amora)» ∧ status

def link (birth : Prop) (status : Prop) := birth → status

theorem agreementOfEvidence (winged : Prop) (birth : Prop) (status : Prop) : report «rabbi-yose-b-chalafta» winged birth → link birth status → ruling «shmuel-(amora)» status ∧ ¬(winged → ¬birth) := by
  unfold report ruling link at *
  grind

theorem distinguishingTheInferences (winged : Prop) (birth : Prop) (status : Prop) : report «rabbi-yose-b-chalafta» winged birth → (¬ruling «shmuel-(amora)» status ↔ ¬link birth status) := by
  unfold report ruling link at *
  grind

end Talmud.WingedFormClassification
