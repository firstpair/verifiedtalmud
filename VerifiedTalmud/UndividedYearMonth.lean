import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:2:3. Rabbi Shmuel bar Yitzḥak requires a month not to be divided between years. The fifteenth of Shevat is raised as an objection.
MODEL: Test the proposed principle on an arbitrary nonempty month with a boundary inside it. Do not resolve the tree-year objection.
-/
namespace Talmud.UndividedYearMonth
open Catalog

def test (v : Person) (length start : Nat) := v=«rabbi-shmuel-b-yitzhak» ∧ 1≤start ∧ start≤length ∧ ¬(0<start-1 ∧ 0<length+1-start)

theorem criterion (l s : Nat) (h : 0<l) :
    test «rabbi-shmuel-b-yitzhak» l s ↔ s=1 := by
  simp [test] at * <;> grind

theorem boundary (l : Nat) (h : 15≤l) :
    test «rabbi-shmuel-b-yitzhak» l 1 ∧ ¬test «rabbi-shmuel-b-yitzhak» l 15 ∧ 0<l-14 := by
  simp [test] at * <;> grind

end Talmud.UndividedYearMonth
