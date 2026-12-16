import VerifiedTalmud.Catalog
/-! 106b:1. Model a sufficient condition while leaving open any additional barriers specific to the rite. The rule carries over to Temple sanctification even if the independent conditions for each rite differ. -/
namespace Talmud.InterpositionInBothWashings
open Catalog

def words : List String := ["עד", "הפרק", "קידוש", "ידים", "ורגלים", "במקדש", "עד", "הפרק", "וכל", "דבר", "שחוצץ", "בטבילה", "בגוף", "חוצץ", "בנטילת", "ידים", "לחולין", "ובקידוש", "ידים", "ורגלים", "במקדש"]

abbrev blocked596 (body other : Bool) := body || other

theorem textualCase (x : Bool) :
    ((words.drop 8).take 9 = ["וכל", "דבר", "שחוצץ", "בטבילה", "בגוף", "חוצץ", "בנטילת", "ידים", "לחולין"]) ∧
    (blocked596 true x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x y : Bool) :
    ((words.drop 17).take 4 = ["ובקידוש", "ידים", "ורגלים", "במקדש"]) ∧
    (blocked596 true x = blocked596 true y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.InterpositionInBothWashings
