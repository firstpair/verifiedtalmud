import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 36a:7-8. Rabbi Yose the Galilean lists neglected gifts to the poor and Rabbi Akiva describes positive duties and remediable prohibitions.
MODEL: Compare direct coverage by the listed gifts with coverage by legal form. No classification of the individual gifts under the second description is assumed.
-/
namespace Talmud.OfferingCategoryReadings
open Catalog

def test (v : Person) (g p r : Prop) := v=«rabbi-yose-hagelili» ∧ g ∨ v=«rabbi-akiva» ∧ (p ∨ r)

theorem criterion (g p r : Prop) :
    test «rabbi-yose-hagelili» g p r ∧ ¬test «rabbi-akiva» g p r ↔ g ∧ ¬p ∧ ¬r := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

theorem boundary (g p r : Prop) (h : g → p ∨ r) :
    (test «rabbi-yose-hagelili» g p r ↔ test «rabbi-akiva» g p r) ↔ ((p ∨ r) → g) := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

end Talmud.OfferingCategoryReadings
