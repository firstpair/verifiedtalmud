import VerifiedTalmud.Catalog

namespace Talmud.MidnightClock
open Catalog
set_option autoImplicit false

/-! SOURCE Berakhot 4a:4–7. MODELING common midnight in discrete
units. Knowing a time and being awake at that time are independent. -/
def knows (estimate : Person → Nat) (time : Nat) (p : Person) := estimate p = time
def covered (estimate : Person → Nat) (p : Person) (reader tolerance : Nat) :=
  estimate p ≤ reader + tolerance ∧ reader ≤ estimate p + tolerance

theorem minimum_margin (e : Person → Nat) (t r w : Nat) (k : knows e t «moses»)
    (h : r ≤ t) : covered e «moses» r w ↔ t-r ≤ w := by
  unfold knows at k
  unfold covered
  omega

theorem identical_knowledge (e : Person → Nat) (t r w : Nat)
    (m : knows e t «moses») (d : knows e t «king-david») :
    covered e «moses» r w ↔ covered e «king-david» r w := by
  unfold knows at m d
  simp [covered,m,d]

theorem early_error (t : Nat) (h : 0 < t) :
    ∃ e r, knows e t «moses» ∧ knows e t «king-david» ∧
      ¬covered e «moses» r 0 ∧ covered e «moses» r 1 := by
  exact ⟨fun _ => t,t-1,by simp [knows,covered]; omega⟩

theorem compared_midnights (today tomorrow period : Nat) (h : 0 < period) :
    (tomorrow = today + period) ↔ (today < tomorrow ∧ tomorrow - today = period) := by
  omega

end Talmud.MidnightClock
