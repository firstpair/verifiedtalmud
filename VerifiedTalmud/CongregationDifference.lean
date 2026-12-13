import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:2:9. Rabbi Yehuda counts converts as an additional congregation beyond the three shared categories.
MODEL: Consider the four listed categories only. For a selection let n≤3 count common categories, c≤1 the additional category and x the count recognized. Let y select Rabbi Yehuda.
-/
namespace Talmud.CongregationDifference
open Catalog

def test (v : Person) (y : Prop) (n c x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (n≤3 ∧ c≤1 ∧ (y → x=n+c) ∧ (¬y → x=n))

theorem criterion (n c a b : Nat) (q : test «rabbi-yehudah-b-ilai» True n c a) (k : test «rabbi-yehudah-b-ilai» False n c b) :
    a-b=c ∧ a≤b+1 := by
  simp [test] at * <;> grind

theorem boundary (n c x : Nat) (q : test «rabbi-yehudah-b-ilai» True n c x) :
    (x=4 ↔ n=3 ∧ c=1) ∧ (test «rabbi-yehudah-b-ilai» False n c x ↔ c=0) := by
  simp [test] at * <;> grind

end Talmud.CongregationDifference
