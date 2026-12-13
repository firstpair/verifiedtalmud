import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 7b:10. Rava obtains four New Years for each view by dropping different entries for Rabbi Meir and Rabbi Shimon.
MODEL: Assume a shared core plus the two alternatives of pilgrimage and animal tithe. Count the retained headings.
-/
namespace Talmud.NewYearOmissionCount
open Catalog

def test (v w : Person) (c n : Nat) (p a : Prop) := v=«rava» ∧ n=c+1 ∧ (w=«rabbi-meir» ∧ ¬p ∧ a ∨ w=«shimon-bar-yochai» ∧ p ∧ ¬a)

theorem criterion (c : Nat) (w : Person) (p a : Prop) (h : test «rava» w c 4 p a) :
    c=3 ∧ (p ↔ ¬a) := by
  simp [test,«rava»,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (c n : Nat) (p a : Prop) :
    test «rava» «rabbi-meir» c n p a ↔ test «rava» «shimon-bar-yochai» c n a p := by
  simp [test,«rava»,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.NewYearOmissionCount
