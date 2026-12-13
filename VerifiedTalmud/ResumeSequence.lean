import VerifiedTalmud.Catalog

namespace Talmud.ResumeSequence
open Catalog

/- SOURCE: Yoma 60a:9–10.
MODELING: For a single interrupted stage compare resumption according to Shimon with restarting that whole stage. Count completed and remaining actions only. -/

def resumeSequence (p : Person) (total : Nat) (done : Nat) (left : Nat) := p=«shimon-bar-yochai» ∧ (done<total ∧ done+left=total)

theorem criterion (total : Nat) (done : Nat) (left : Nat) (h : resumeSequence «shimon-bar-yochai» total done left) : total-left=done ∧ 0<left := by
  unfold resumeSequence at *
  grind

theorem consequence (total : Nat) (done : Nat) (left : Nat) (h : resumeSequence «shimon-bar-yochai» total done left) : total=left ↔ done=0 := by
  unfold resumeSequence at *
  grind

end Talmud.ResumeSequence
