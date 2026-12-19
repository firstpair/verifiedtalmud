import VerifiedTalmud.Catalog
/-! 20a:6. The flag says whether large. Not. -/
namespace Talmud.LargeMatForRoofing
open Catalog

def words : List String := ["ת\"ר", "מחצלת", "של", "שיפה", "ושל", "גמי", "גדולה", "מסככין", "בה", "קטנה", "אין", "מסככין", "בה", "של", "קנים", "ושל", "חילת", "גדולה", "מסככין", "בה", "ארוגה", "אין", "מסככין", "בה"]

abbrev roof5182 (large : Bool) : Bool := large

theorem textualCase  :
    ((words.drop 1).take 8 = ["מחצלת", "של", "שיפה", "ושל", "גמי", "גדולה", "מסככין", "בה"]) ∧
    (roof5182 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["קטנה", "אין", "מסככין", "בה"]) ∧
    (roof5182 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LargeMatForRoofing
