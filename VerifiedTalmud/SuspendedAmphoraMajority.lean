import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 1:8:6. The objection counts Rabbi Meir and Rabbi Shimon together against Rabbi Yose in the first amphora case.
MODEL: Test the proposed majority alone. Count one vote for each cited view and ask what happens if either supporting interpretation is withheld. This is not a final ruling.
-/
namespace Talmud.SuspendedAmphoraMajority
open Catalog

def test (v : Person) (ally opponent : Person) (first second against : Nat) := v=«rabbi-meir» ∧ ally=«shimon-bar-yochai» ∧ opponent=«rabbi-yose-b-chalafta» ∧ first≤1 ∧ second≤1 ∧ against=1 ∧ against<first+second

theorem criterion (a b : Nat) :
    test «rabbi-meir» «shimon-bar-yochai» «rabbi-yose-b-chalafta» a b 1 ↔ a=1 ∧ b=1 := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rabbi-meir» «shimon-bar-yochai» «rabbi-yose-b-chalafta» a b c) :
    a+b=c+1 ∧ ¬(c+1<a+b) := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.SuspendedAmphoraMajority
