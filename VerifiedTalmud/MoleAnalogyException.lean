import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:1:4. The pair of interpretations reported for Rabbi Abbahu and the rabbis includes a land-sea rule with a mole exception.
MODEL: Do not assign this view to either speaker. Compare an unqualified parallel with a restricted one on a single species.
-/
namespace Talmud.MoleAnalogyException
open Catalog

def test (v : Person) (l m z : Prop) := v=«rabbi-abahu» ∧ ((l ∧ ¬z → m))

theorem criterion (l m z : Prop) :
    test «rabbi-abahu» l m z ∧ ¬(l → m) ↔ l ∧ ¬m ∧ z := by
  simp [test] at * <;> grind

theorem boundary (l m z : Prop) (h : test «rabbi-abahu» l m z) :
    (¬m → ¬l) ↔ (l ∧ z → m) := by
  simp [test] at * <;> grind

end Talmud.MoleAnalogyException
