import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 2:6:6. Rabbi Yose ben Hanina invokes stones of ten and eight cubits in reply to the question about silver.
MODEL: Compare those two cited sizes with a hypothetical size bound for moving a stone. The bound is illustrative and no physical capacity or historical conclusion is inferred.
-/
namespace Talmud.SilverStoneScale
open Catalog

def test (v : Person) (x b : Nat) := v=«rabbi-yose-b-chanina» ∧ ((x=8 ∨ x=10) ∧ x≤b)

theorem criterion (b : Nat) :
    test «rabbi-yose-b-chanina» 8 b ∧ ¬test «rabbi-yose-b-chanina» 10 b ↔ b=8 ∨ b=9 := by
  simp [test] at * <;> omega

theorem boundary (x b : Nat) (h : test «rabbi-yose-b-chanina» x b) (q : b<10) :
    x=8 ∧ b-x≤1 := by
  simp [test] at * <;> omega

end Talmud.SilverStoneScale
