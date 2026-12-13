import VerifiedTalmud.Catalog

namespace Talmud.CourtyardMargins
open Catalog
set_option autoImplicit false

/- Integral handbreadths. Ten and eleven cubits give a six-unit margin. -/
def exampleCase (p : Person) (a b : Nat) :=
  p = «rav-adda-b-avimi» ∧ 10*6+a+b = 11*6

def reconciliation (p : Person) (a b : Nat) :=
  p = «rav-zera» ∧ ((0 < a ∧ 0 < b) ∨ 4 ≤ a ∨ 4 ≤ b)

theorem budget (a b : Nat) (h : exampleCase «rav-adda-b-avimi» a b) :
    ¬(4 ≤ a ∧ 4 ≤ b) ∧ ((3 ≤ a ∧ 3 ≤ b) ↔ a = 3 ∧ b = 3) := by
  unfold exampleCase at h
  omega

theorem all_splits (a b : Nat) (h : exampleCase «rav-adda-b-avimi» a b) :
    reconciliation «rav-zera» a b := by
  unfold exampleCase at h
  exact ⟨rfl,by omega⟩

theorem sufficient_total (n : Nat) :
    (∀ a b, a+b = n → reconciliation «rav-zera» a b) ↔ 4 ≤ n := by
  constructor
  · intro h
    have e := (h n 0 (by omega)).2
    omega
  · intro h a b e
    exact ⟨rfl,by omega⟩

theorem balanced_exception :
    reconciliation «rav-zera» 1 1 ∧ ¬reconciliation «rav-zera» 2 0 := by
  simp [reconciliation]

end Talmud.CourtyardMargins
