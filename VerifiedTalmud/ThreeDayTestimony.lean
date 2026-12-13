import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 16:3:5. Levi’s three-day account accompanies the testimony limit.
MODEL: Count the day of departure as the first of three, excluding the next day after the third. This is an indexing convention for the textual account only.
-/
namespace Talmud.ThreeDayTestimony
open Catalog

def test (v : Person) (first observation : Nat) := v=«rabbi-levi» ∧ first≤observation ∧ observation<first+3

theorem criterion (a b n : Nat) (_h : a≤b) (_k : test «rabbi-levi» a n) (_l : test «rabbi-levi» b n) :
    b-a≤2 := by
  simp [test] at * <;> grind

theorem boundary (a n : Nat) :
    test «rabbi-levi» a n ∧ test «rabbi-levi» (a+2) n ↔ n=a+2 := by
  simp [test] at * <;> grind

end Talmud.ThreeDayTestimony
