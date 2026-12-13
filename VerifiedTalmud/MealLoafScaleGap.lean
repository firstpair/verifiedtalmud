import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 64b:8. Rabbi Yohanan ben Beroka and Rabbi Shimon give different two-meal bread measures.
MODEL: Before any baker adjustments, take 48 pundeyon per sela and six kav per se’a. In eighteenth-kav units the first loaf is nine and two thirds of one third kav is four. Test sufficient stock for n pairs.
-/
namespace Talmud.MealLoafScaleGap
open Catalog

def test (v : Person) (n x : Nat) := (v=«rabbi-yohanan-b-berokah» ∧ 9*n≤x) ∨ (v=«shimon-bar-yochai» ∧ 4*n≤x)

theorem criterion (n x : Nat) :
    test «shimon-bar-yochai» n x ∧ ¬test «rabbi-yohanan-b-berokah» n x ↔ 4*n≤x ∧ x<9*n := by
  simp [test,«rabbi-yohanan-b-berokah»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (n x : Nat) (h : test «rabbi-yohanan-b-berokah» n x) :
    test «shimon-bar-yochai» (2*n+n/4) x ∧ ¬test «shimon-bar-yochai» (2*n+n/4+1) (9*n) := by
  simp [test,«rabbi-yohanan-b-berokah»,«shimon-bar-yochai»] at * <;> grind

end Talmud.MealLoafScaleGap
