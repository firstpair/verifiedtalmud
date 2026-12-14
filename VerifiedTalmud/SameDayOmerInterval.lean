import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 5a:3-5. Reish Lakish separates fitness of the handful from release of the remainder by a replacement.
MODEL: Use the proposed same-day explanation only. Times run from the first service to the replacement and end of day with a current assessment between them.
-/
namespace Talmud.SameDayOmerInterval
open Catalog

def test (v : Person) (f r d t : Nat) := v=«rabbi-shimon-b-lakish» ∧ (f≤t ∧ t<r ∧ r<d)

theorem criterion (f r d t : Nat) (q : test «rabbi-shimon-b-lakish» f r d t) :
    r-f>t-f ∧ d-t>r-t := by
  simp [test] at * <;> grind

theorem boundary (f r d t x : Nat) (q : test «rabbi-shimon-b-lakish» f r d t) :
    test «rabbi-shimon-b-lakish» f r d (t+x) ↔ x<r-t := by
  simp [test] at * <;> grind

end Talmud.SameDayOmerInterval
