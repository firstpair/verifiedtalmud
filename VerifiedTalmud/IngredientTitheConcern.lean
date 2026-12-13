import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:3:4. Rabbi Yohanan’s treatment of meat and eggs is explained by concern for fluids in them.
MODEL: Compare checking only the principal ingredient with also checking a possible liquid component subject to tithing. Concern is not certain liability.
-/
namespace Talmud.IngredientTitheConcern
open Catalog

def test (v : Person) (p l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (p ∨ l)

theorem criterion (p l : Prop) :
    test «rabbi-yochanan-b-napacha» p l ∧ ¬test «rabbi-yochanan-b-napacha» p False ↔ ¬p ∧ l := by
  simp [test] at * <;> grind

theorem boundary (p l m : Prop) (q : l ↔ ¬m) :
    (test «rabbi-yochanan-b-napacha» p l ↔ test «rabbi-yochanan-b-napacha» p m) ↔ p := by
  simp [test] at * <;> grind

end Talmud.IngredientTitheConcern
