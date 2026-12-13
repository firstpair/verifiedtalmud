import VerifiedTalmud.Catalog

namespace Talmud.DealerReturn
open Catalog
set_option autoImplicit false

/-! Necessary tests for readmission, not a sufficient legal test. -/
def timeGate (p : Option Person) (cycles : Nat) (examined : Prop) :=
  examined ∧ (if p = some «rabbi-yose-b-chalafta» then 2 else 1) ≤ cycles

def remedy (p : Person) (proceeds returned : Nat) :=
  p = «rabbi-nehemiyah» ∧ proceeds ≤ returned

theorem disagreement (n : Nat) (e : Prop) :
    timeGate none n e ∧ ¬timeGate (some «rabbi-yose-b-chalafta») n e ↔
    e ∧ n = 1 := by
  simp [timeGate]
  grind

theorem later_review (p : Option Person) (a b : Nat) (e : Prop)
    (h : timeGate p a e) (u : a ≤ b) : timeGate p b e :=
  ⟨h.1, Nat.le_trans h.2 u⟩

theorem verbal_only (n : Nat) (pos : 0 < n) :
    ¬remedy «rabbi-nehemiyah» n 0 := by
  exact fun h => Nat.not_le.mpr pos h.2

theorem independent (n : Nat) (pos : 0 < n) :
    (∃ c r, timeGate (some «rabbi-yose-b-chalafta») c True ∧ ¬remedy «rabbi-nehemiyah» n r) ∧
    (∃ c r, remedy «rabbi-nehemiyah» n r ∧ ¬timeGate none c True) := by
  exact ⟨⟨2,0,by simp [timeGate],verbal_only n pos⟩,⟨0,n,⟨rfl,Nat.le_refl _⟩,by simp [timeGate]⟩⟩

theorem remaining (n r : Nat) :
    remedy «rabbi-nehemiyah» n (r + (n-r)) ∧
    ∀ d, remedy «rabbi-nehemiyah» n (r+d) → n-r ≤ d := by
  constructor
  · exact ⟨rfl,by omega⟩
  · intro d h
    have := h.2
    omega

end Talmud.DealerReturn
