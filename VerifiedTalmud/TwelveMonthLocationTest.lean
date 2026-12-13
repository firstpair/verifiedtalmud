import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 48b:13-14. A reported twelve-month delay in the Land of Israel is compared with Rabbi Shimon ben Elazar’s location restrictions.
MODEL: Model compatibility with the two stated bars on positive delay, distinguishing the Land and border towns. Compare the alternative twelve-month allowance without deciding other locations.
-/
namespace Talmud.TwelveMonthLocationTest
open Catalog

def test (v : Person) (l b : Prop) (n : Nat) := v=«rabbi-shimon-b-elazar» ∧ (((l ∨ b) → n=0))

theorem criterion (l b : Prop) (n : Nat) :
    n≤12 ∧ ¬test «rabbi-shimon-b-elazar» l b n ↔ (l ∨ b) ∧ 0<n ∧ n≤12 := by
  simp [test] at * <;> grind

theorem boundary (l b : Prop) (n : Nat) (q : test «rabbi-shimon-b-elazar» l b n) (h : 0<n) :
    ¬l ∧ ¬b ∧ test «rabbi-shimon-b-elazar» l b (n+1) := by
  simp [test] at * <;> grind

end Talmud.TwelveMonthLocationTest
