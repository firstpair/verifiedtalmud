import VerifiedTalmud.Catalog

namespace Talmud.EarlierBirthEvidence
open Catalog

/- SOURCE: Niddah 42b:6–7.
MODELING: Compare Rava's revised reckoning after hearing the prior evening detail with a count from the later reported day. Assume consecutive dates and an eighth day counted inclusively. No medical decision is modeled. -/

def revised (p : Person) (earlierDay : Nat) (reportedDay : Nat) (appointment : Nat) := p=rava ∧ reportedDay=earlierDay+1 ∧ appointment=earlierDay+7

def original (reportedDay : Nat) (appointment : Nat) := appointment=reportedDay+7

theorem onedayDisplacement (earlierDay : Nat) (reportedDay : Nat) (appointment : Nat) : revised rava earlierDay reportedDay appointment → ∀ t, original reportedDay t → t=appointment+1 := by
  unfold revised original at *
  grind

theorem earlierCutoff (earlierDay : Nat) (reportedDay : Nat) (appointment : Nat) : revised rava earlierDay reportedDay appointment → appointment=reportedDay+6 ∧ ¬original reportedDay appointment := by
  unfold revised original at *
  grind

end Talmud.EarlierBirthEvidence
