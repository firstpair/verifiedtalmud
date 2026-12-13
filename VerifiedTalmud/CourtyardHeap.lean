import VerifiedTalmud.Catalog

namespace Talmud.CourtyardHeap
open Catalog
set_option autoImplicit false

def permits (p : Person) (yard nearby heap : Prop) :=
  yard ∧ (p = «rabbi-eliezer-b-hyrcanus» ∨ (nearby ∧ ¬heap))

theorem disagreement (y n h : Prop) (x : Person) (other : x ≠ «rabbi-eliezer-b-hyrcanus») :
    permits «rabbi-eliezer-b-hyrcanus» y n h ∧ ¬permits x y n h ↔ y ∧ (¬n ∨ h) := by
  unfold permits
  grind

theorem heap_test (x : Person) (other : x ≠ «rabbi-eliezer-b-hyrcanus») :
    permits «rabbi-eliezer-b-hyrcanus» True True True ∧ ¬permits x True True True ∧ permits x True True False := by
  simp [permits,other]

end Talmud.CourtyardHeap
