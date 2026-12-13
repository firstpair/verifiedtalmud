import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 6:1:14. Rabbi Hananiah ben Gamliel assigns five entries to each tablet and Rabbi Shimon ben Yohai twenty.
MODEL: Count written occurrences, not unique commandments. Compare the Sages’ intermediate ten per tablet.
-/
namespace Talmud.TabletRepetitionTotals
open Catalog

def test (v : Person) (a b : Nat) := (v=«rabbi-hananiah-b-gamaliel» ∧ a=5 ∧ b=5) ∨ (v=«shimon-bar-yochai» ∧ a=20 ∧ b=20)

theorem criterion (a b c d : Nat) (q : test «rabbi-hananiah-b-gamaliel» a b) (k : test «shimon-bar-yochai» c d) :
    c+d=4*(a+b) ∧ c=a+b+10 := by
  simp [test,«rabbi-hananiah-b-gamaliel»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (a b c d x : Nat) (q : test «rabbi-hananiah-b-gamaliel» a b) (k : test «shimon-bar-yochai» c d) :
    (2*x=c ∧ x=2*a) ↔ x=10 := by
  simp [test,«rabbi-hananiah-b-gamaliel»,«shimon-bar-yochai»] at * <;> grind

end Talmud.TabletRepetitionTotals
