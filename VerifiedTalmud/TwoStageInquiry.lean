import VerifiedTalmud.Catalog

namespace Talmud.TwoStageInquiry
open Catalog

/- SOURCE: Beitzah 27b:1–2.
MODELING: Rava’s initial observation and later inquiry into circumstances. Count festival start separately from return for questioning. -/

def orderRule (p : Person) (inspection : Nat) (festival : Nat) (question : Nat) := p=rava ∧ inspection<festival ∧ festival≤question

theorem earlierInspection (inspection : Nat) (festival : Nat) (question : Nat) : orderRule rava inspection festival question → inspection<question ∧ inspection≠festival := by
  unfold orderRule at *
  grind

theorem elapsedComponents (inspection : Nat) (festival : Nat) (question : Nat) : orderRule rava inspection festival question → question-inspection=(festival-inspection)+(question-festival) := by
  unfold orderRule at *
  grind

end Talmud.TwoStageInquiry
