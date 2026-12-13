import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 31b:12. Rabbi Shimon explains the single in-court count by loss of the ability to reverse denial.
MODEL: Extend the five-oath example to repeated oaths of the same kind before the same testimony. Hold final denial fixed.
-/
namespace Talmud.CourtFinality
open Catalog

def test (v : Person) (outside : Bool) (n : Nat) := if v=«shimon-bar-yochai» ∧ outside=false then min 1 n else n

theorem separation (n : Nat) :
    test «shimon-bar-yochai» true n>test «shimon-bar-yochai» false n ↔ n≥2 := by
  simp [test] at * <;> omega

theorem aggregation (a b : Nat) :
    test «shimon-bar-yochai» false (a+b)=test «shimon-bar-yochai» false a+test «shimon-bar-yochai» false b ↔ a=0 ∨ b=0 := by
  simp [test] at * <;> omega

end Talmud.CourtFinality
