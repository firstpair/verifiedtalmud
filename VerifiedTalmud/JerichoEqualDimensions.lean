import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 54b:11. The wall’s equal width and height support the distinction between falling over and sinking at Jericho.
MODEL: Model a rectangular section rotated a quarter turn on level ground versus sinking vertically. Ignore breakup and model clearance by a height bound, without treating the narrative as an engineering record.
-/
namespace Talmud.JerichoEqualDimensions
open Catalog

def test (u : Prop) (h b k : Nat) := (u ∧ h≤k ∨ ¬u ∧ b≤k)

theorem criterion (h b k : Nat) (e : h=b) :
    (test True h b k ↔ test False h b k) ∧ (h>k → ¬test False h b k) := by
  simp [test] at * <;> omega

theorem boundary (h b k : Nat) :
    ¬test True h b k ∧ test False h b k ↔ b≤k ∧ k<h := by
  simp [test] at * <;> omega

end Talmud.JerichoEqualDimensions
