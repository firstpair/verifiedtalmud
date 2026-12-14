import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 5:1:6. Rabbi Jonah transmits the priestly-giving requirement and the discussion limits the competing derivation.
MODEL: Compare a universal requirement of priestly suitability with restricting it to items that must actually be delivered. Hold sanctifiability fixed as a separate test.
-/
namespace Talmud.PriestlyGiftRestriction
open Catalog

def test (v : Person) (s g d : Prop) := v=«rabbi-yonah» ∧ (s ∧ (d → g))

theorem criterion (s g d : Prop) :
    test «rabbi-yonah» s g d ∧ ¬test «rabbi-yonah» s g True ↔ s ∧ ¬g ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (s g : Prop) :
    (test «rabbi-yonah» s g False ↔ test «rabbi-yonah» s g True) ↔ (s → g) := by
  simp [test] at * <;> grind

end Talmud.PriestlyGiftRestriction
