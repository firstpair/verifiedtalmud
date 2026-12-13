import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 10a:15. Abaye cites a winter house and a summer house against Rava’s explanation. The reply distinguishes qualified designations from the unqualified noun.
MODEL: Test year-round suitability against the two seasonal descriptions. Do not resolve later objections.
-/
namespace Talmud.SeasonalHouseObjection
open Catalog

def test (v : Person) (summer winter : Prop) := v=«rava» ∧ summer ∧ winter ∨ v=«abaye» ∧ (summer ∨ winter)

theorem criterion (s w : Prop) :
    test «abaye» s w ∧ ¬test «rava» s w ↔ (s ↔ ¬w) := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (s w : Prop) :
    test «abaye» s False ∧ test «abaye» False w ↔ test «rava» s w := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.SeasonalHouseObjection
