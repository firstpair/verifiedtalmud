import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 2:6:12. Yoḥanan asks the Prince to replace his linen gown with wool and appeals to royal beauty.
MODEL: Compare a binary material test in this audience with the weaker requirement of being clothed. Assume wool and linen are the only gown choices.
-/
namespace Talmud.AudienceGarments
open Catalog

def test (v : Person) (covered wool required : Prop) := v=«rabbi-yochanan-b-napacha» ∧ covered ∧ (required → wool)

theorem criterion (c w : Prop) :
    test «rabbi-yochanan-b-napacha» c w False ∧ ¬test «rabbi-yochanan-b-napacha» c w True ↔ c ∧ ¬w := by
  simp [test] at * <;> grind

theorem boundary (c w : Prop) :
    (test «rabbi-yochanan-b-napacha» c w False ↔ test «rabbi-yochanan-b-napacha» c w True) ↔ (c → w) := by
  simp [test] at * <;> grind

end Talmud.AudienceGarments
