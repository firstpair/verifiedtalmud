import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 4:1:8. Rabbi Yehoshua ben Levi gives a factor of thirty-six and Rabbi Hizkiyah rejects half a perutah.
MODEL: Intersect the two numerical screens as an exercise, using half-perutah units for coin and produce. This does not ascribe an agreement on redemption law.
-/
namespace Talmud.SecondTitheDenominations
open Catalog

def test (v : Person) (c x : Nat) := v=«rabbi-yehoshua-b-levi» ∧ x≤36*c ∨ v=«rabbi-hizkiyah» ∧ 2≤c

theorem criterion (c x : Nat) :
    test «rabbi-yehoshua-b-levi» c x ∧ test «rabbi-hizkiyah» c x ↔ 2≤c ∧ (x+35)/36≤c := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-hizkiyah»] at * <;> omega

theorem boundary (x : Nat) :
    test «rabbi-yehoshua-b-levi» 1 x ∧ ¬test «rabbi-hizkiyah» 1 x ∧ test «rabbi-yehoshua-b-levi» 2 x ∧ test «rabbi-hizkiyah» 2 x ↔ x≤36 := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-hizkiyah»] at * <;> grind

end Talmud.SecondTitheDenominations
