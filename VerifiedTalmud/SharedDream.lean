import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 56a:2. Bar Haddaya gives opposite business forecasts for the identical verse heard by Abaye and Rava.
MODEL: Code profit as true. Compare the reported interpretations, not their fulfillment.
-/
namespace Talmud.SharedDream
open Catalog

def test (v : Person) (profit : Prop) := profit ↔ v=«abaye»

theorem impossible (p : Prop) :
    ¬(test «abaye» p ∧ test «rava» p) := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem opposite (p q : Prop) (h : test «abaye» p) (k : test «rava» q) :
    ¬(p ↔ q) ∧ test «abaye» (¬q) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.SharedDream
