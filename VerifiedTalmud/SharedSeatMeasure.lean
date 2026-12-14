import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 17b:5-7. Rabbi Shimon explains the joining of materials by a common seat measure.
MODEL: Use square side lengths in handbreadths. The four individual sizes range from three to six. Compare every listed adjacent pair with the one-handbreadth seat threshold without extrapolating to arbitrary mixtures.
-/
namespace Talmud.SharedSeatMeasure
open Catalog

def test (v : Person) (n x : Nat) := v=«shimon-bar-yochai» ∧ (3≤n ∧ n<6 ∧ 1≤x ∧ x<n ∧ x<n+1)

theorem criterion (n x : Nat) (h : test «shimon-bar-yochai» n x) :
    x≤4 ∧ (x=4 → n=5) := by
  simp [test] at * <;> grind

theorem boundary (x : Nat) :
    test «shimon-bar-yochai» 3 x ∧ test «shimon-bar-yochai» 4 x ∧ test «shimon-bar-yochai» 5 x ↔ x=1 ∨ x=2 := by
  simp [test] at * <;> grind

end Talmud.SharedSeatMeasure
