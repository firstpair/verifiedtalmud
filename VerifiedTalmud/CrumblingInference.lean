import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:1:3. Rabbi Yirmeya’s loaf-sized reading is challenged by distinguishing crumbling that nullifies the bread.
MODEL: Model two possible defenses of disposal, effective nullification and permission to feed ownerless animals. Keep the final denial of the second defense separate from the initial suggestion.
-/
namespace Talmud.CrumblingInference
open Catalog

def test (v : Person) (n f p : Prop) := v=«rabbi-yirmeyah» ∧ ((p → n ∨ f))

theorem criterion (n f : Prop) :
    test «rabbi-yirmeyah» n f True ∧ ¬test «rabbi-yirmeyah» n False True ↔ ¬n ∧ f := by
  simp [test] at * <;> grind

theorem boundary (n f p : Prop) (h : test «rabbi-yirmeyah» n f p) (k : ¬f) :
    (p → n) ∧ (test «rabbi-yirmeyah» False f p ↔ ¬p) := by
  simp [test] at * <;> grind

end Talmud.CrumblingInference
