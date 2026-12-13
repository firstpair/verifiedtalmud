import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 41b:6. For figs and grapes during the meal Rav Huna requires a prior blessing, Rav Sheshet both, and Rabbi Ḥiyya lets bread cover foods.
MODEL: Represent required additional blessings by before and after positions.
-/
namespace Talmud.FruitBlessings
open Catalog

def test (v : Person) (before : Prop) := v=«rav-sheshet» ∨ v=«rav-huna» ∧ before

theorem discriminate (b : Prop) :
    (test «rav-huna» b ↔ test «rav-sheshet» b) ↔ b := by
  simp [test,«rav-huna»,«rav-sheshet»]

theorem remaining (b : Prop) :
    (test «rav-huna» b ↔ test «rabbi-chiyya» b) ↔ ¬b := by
  simp [test,«rav-huna»,«rav-sheshet»,«rabbi-chiyya»] at * <;> grind

end Talmud.FruitBlessings
