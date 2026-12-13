import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 33a:1-3. The objection to Reish Lakish distinguishes benefit from food from benefit leading to food in Rava’s formulation.
MODEL: Compare the narrow source reading with the preparation reading. Ignore Rav Pappa’s disputed indirect examples.
-/
namespace Talmud.FoodDirection
open Catalog

def test (v : Person) (fromFood toFood : Prop) := (v=«rabbi-shimon-b-lakish» ∧ fromFood) ∨ (v=«rava» ∧ toFood)

theorem cross (p q : Prop) :
    (test «rabbi-shimon-b-lakish» p q ↔ ¬test «rava» p q) ↔ ¬(p ↔ q) := by
  simp [test,«rabbi-shimon-b-lakish»,«rava»] at * <;> grind

theorem witness :
    (test «rabbi-shimon-b-lakish» True False ∧ ¬test «rava» True False) ∧ (test «rava» False True ∧ ¬test «rabbi-shimon-b-lakish» False True) := by
  simp [test,«rabbi-shimon-b-lakish»,«rava»] at * <;> grind

end Talmud.FoodDirection
