import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 4:4:6. Rabbi Shimon’s stated exception for elevation offerings differs from Rabbi Shimon ben Yehuda’s report in his name.
MODEL: Follow the English grouping of the punctuated second report. Compare substitution counts for otherwise eligible female designations.
-/
namespace Talmud.FemaleSubstitutionCounts
open Catalog

def test (v : Person) (e p a n : Nat) := v=«shimon-bar-yochai» ∧ n=e ∨ v=«rabbi-shimon-b-yehudah» ∧ n=0 ∧ n≤e+p+a

theorem criterion (e p a : Nat) :
    test «shimon-bar-yochai» e p a 0 ∧ test «rabbi-shimon-b-yehudah» e p a 0 ↔ e=0 := by
  simp [test,«shimon-bar-yochai»,«rabbi-shimon-b-yehudah»] at * <;> grind

theorem boundary (e p a n : Nat) (h : test «shimon-bar-yochai» e p a n) :
    e+p+a-n=p+a ∧ (test «rabbi-shimon-b-yehudah» e p a n ↔ e=0) := by
  simp [test,«shimon-bar-yochai»,«rabbi-shimon-b-yehudah»] at * <;> grind

end Talmud.FemaleSubstitutionCounts
