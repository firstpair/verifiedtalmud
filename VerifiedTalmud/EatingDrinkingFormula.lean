import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:3:4-7. The discussion contrasts an oath against eating with Rabbi’s explicit double wording and distinguishes drinking-only language.
MODEL: Compare the inferred scope for ordinary edible and drinkable items. Leave the disputed derivation from the double wording open.
-/
namespace Talmud.EatingDrinkingFormula
open Catalog

def test (v : Person) (eatingClause drinkingClause ate drank : Prop) := v=«rabi» ∧ (eatingClause ∧ (ate ∨ drank) ∨ drinkingClause ∧ drank)

theorem criterion (a d : Prop) :
    test «rabi» True False a d ∧ ¬test «rabi» False True a d ↔ a ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (a d : Prop) :
    (test «rabi» True True a d ↔ test «rabi» True False a d) ∧ (d → test «rabi» False True a d) := by
  simp [test] at * <;> grind

end Talmud.EatingDrinkingFormula
