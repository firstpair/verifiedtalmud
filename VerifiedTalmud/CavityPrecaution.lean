import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 50b:12-14. Rabbi Abba transmits agreement on an actual collapse. The resolution moves disagreement to a precaution before collapse.
MODEL: Compare grounds barring replacement. Distinguish a realized collapse from the feared possibility.
-/
namespace Talmud.CavityPrecaution
open Catalog

def test (v : Person) (collapsed risk guard : Prop) := v=«rabbi-abba» ∧ (collapsed ∨ guard ∧ risk)

theorem criterion (c r : Prop) :
    test «rabbi-abba» c r True ∧ ¬test «rabbi-abba» c r False ↔ ¬c ∧ r := by
  simp [test] at * <;> grind

theorem boundary (c r : Prop) :
    (∀ g : Prop, test «rabbi-abba» c r g) ↔ c := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h g
    simp [test,h]

end Talmud.CavityPrecaution
