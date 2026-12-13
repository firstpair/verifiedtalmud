import VerifiedTalmud.Catalog

namespace Talmud.BezalelSequence
open Catalog
set_option autoImplicit false

/- Assign distinct positions in a three-task plan. -/
def message (speaker recipient : Person) (tent ark vessels : Nat) :=
  speaker = «moses» ∧ recipient = «betzalel» ∧ ark < vessels ∧ vessels < tent

def storage (tent ark vessels : Nat) := tent < ark ∧ tent < vessels

theorem reversal (t a v : Nat) (h : message «moses» «betzalel» t a v) :
    ¬storage t a v ∧ storage a v t := by
  unfold message at h
  unfold storage
  omega

theorem unique_repair (t a v : Nat) (h : storage t a v)
    (order : a < v) (last : v < 3) :
    t = 0 ∧ a = 1 ∧ v = 2 := by
  unfold storage at h
  omega

theorem underdetermination :
    storage 0 1 2 ∧ storage 0 2 1 ∧
      message «moses» «betzalel» 2 0 1 := by
  simp [storage,message]

end Talmud.BezalelSequence
