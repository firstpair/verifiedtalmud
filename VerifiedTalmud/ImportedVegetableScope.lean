import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 6:4:4. Crispus reports Ḥananiah ben Gamliel’s distinction before and after permission to import vegetables.
MODEL: Compare whether a general vegetable vow reaches an item that only counts by the field-vegetable extension.
-/
namespace Talmud.ImportedVegetableScope
open Catalog

def test (v : Person) (teacher : Person) (ordinary sabbatical imports : Prop) := v=«rebbi-crispus» ∧ teacher=«rabbi-hananiah-b-gamaliel» ∧ (ordinary ∨ sabbatical ∧ ¬imports)

theorem criterion (o s : Prop) :
    test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» o s False ∧ ¬test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» o s True ↔ ¬o ∧ s := by
  simp [test,«rebbi-crispus»,«rabbi-hananiah-b-gamaliel»] at * <;> grind

theorem boundary (o i : Prop) :
    (test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» o True i ↔ test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» o False i) ↔ o ∨ i := by
  simp [test,«rebbi-crispus»,«rabbi-hananiah-b-gamaliel»] at * <;> grind

end Talmud.ImportedVegetableScope
