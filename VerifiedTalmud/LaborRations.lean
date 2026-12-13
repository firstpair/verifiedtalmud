import VerifiedTalmud.Catalog

namespace Talmud.LaborRations
open Catalog
set_option autoImplicit false

/-! The workers' reliance is described from their point of view.
The father can withhold approval without their knowing it. -/
def relies (employer : Person) (confirmed : Person → Prop) (start notice now : Nat) :=
  confirmed employer ∨ (start ≤ now ∧ start ≤ notice)

def timely (start notice : Nat) := notice < start

theorem at_start (a : Person → Prop) (s n : Nat) (h : ¬a «rabbi-yochanan-b-matia») :
    ¬relies «rabbi-yochanan-b-matia» a s n s ↔ timely s n := by
  simp [relies,timely,h]

theorem reliance_window (a : Person → Prop) (s n t : Nat)
    (h : ¬a «rabbi-yochanan-b-matia») :
    relies «rabbi-yochanan-b-matia» a s n t ↔ s ≤ min n t := by
  simp [relies,h]
  omega

theorem not_actual (s n : Nat) (k : s ≤ n) :
    ∃ a : Person → Prop, ¬a «rabbi-yochanan-b-matia» ∧
      relies «rabbi-yochanan-b-matia» a s n s :=
  ⟨fun _ => False,id,Or.inr ⟨Nat.le_refl _,k⟩⟩

theorem latest (s : Nat) (h : 0 < s) :
    timely s (s-1) ∧ ∀ n, timely s n → n ≤ s-1 := by
  unfold timely
  constructor
  · omega
  · intro n
    omega

/-- A benchmark shown insufficient in the father's warning. -/
theorem feast_bound (rank : Person → Nat) (adequate : Nat → Prop)
    (mono : ∀ x y, x ≤ y → adequate x → adequate y)
    (h : ¬adequate (rank «king-solomon»)) (x : Nat) (k : adequate x) :
    rank «king-solomon» < x := by
  exact Nat.lt_of_not_ge fun le => h (mono _ _ le k)

end Talmud.LaborRations
