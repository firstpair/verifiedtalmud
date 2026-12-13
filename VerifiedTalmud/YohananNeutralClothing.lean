import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:3:4. Rabbi Yohanan asks for neither white nor black to avoid shame under either outcome.
MODEL: Reconstruct the reasoning with the two extreme colors risky in opposite outcomes. This is a model of his precaution, not a general symbolism.
-/
namespace Talmud.YohananNeutralClothing
open Catalog

def test (v : Person) (a b j : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((j → ¬b) ∧ (¬j → ¬a))

theorem criterion (a b : Prop) :
    test «rabbi-yochanan-b-napacha» a b True ∧ test «rabbi-yochanan-b-napacha» a b False ↔ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b j : Prop) (q : test «rabbi-yochanan-b-napacha» a b j) :
    ¬test «rabbi-yochanan-b-napacha» a b (¬j) ↔ a ∨ b := by
  simp [test] at * <;> grind

end Talmud.YohananNeutralClothing
