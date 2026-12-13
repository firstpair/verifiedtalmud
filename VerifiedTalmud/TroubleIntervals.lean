import VerifiedTalmud.Catalog

namespace Talmud.TroubleIntervals
open Catalog
set_option autoImplicit false

def orderTest (p : Person) (f v w o : Nat) := p=«abaye» ∧ (f=o+3 ∧ v=o+6 ∧ w=o+7)

theorem intervals (f v w o : Nat) (h : orderTest «abaye» f v w o) : f+3=v ∧ v+1=w ∧ w-f=4 := by
  unfold orderTest at *
  grind

theorem reconstruct (f v w : Nat) : (∃ o : Nat, orderTest «abaye» f v w o) ↔ 3≤f ∧ v=f+3 ∧ w=f+4 := by
  constructor
  · rintro ⟨o,h⟩
    unfold orderTest at h
    grind
  · intro h
    exact ⟨f-3,by unfold orderTest <;> grind⟩

end Talmud.TroubleIntervals
