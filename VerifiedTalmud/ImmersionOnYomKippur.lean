import VerifiedTalmud.Catalog
/-! 88a:1. Havdala. As usual. -/
namespace Talmud.ImmersionOnYomKippur
open Catalog

def words : List String := ["מפני", "שצריך", "לומר", "הבדלה", "בחונן", "הדעת", "תנאי", "היא", "דתניא", "כל", "חייבי", "טבילות", "טובלין", "כדרכן", "ביום", "הכפורים", "נדה", "ויולדת", "טובלות", "כדרכן", "בלילי", "יוה\"כ"]

abbrev immerse4147 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["מפני", "שצריך", "לומר", "הבדלה", "בחונן", "הדעת"]) ∧
    (immerse4147 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["כל", "חייבי", "טבילות", "טובלין", "כדרכן", "ביום", "הכפורים"]) ∧
    (immerse4147 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersionOnYomKippur
