import VerifiedTalmud.Catalog
/-! 74a:17. Include the obligatory. Those are more. -/
namespace Talmud.ObligatoryTenthMore
open Catalog

def words : List String := ["אדרבה", "חובתו", "הוה", "ליה", "לרבויי", "שכן", "עשרון", "חובה", "הנך", "נפישן"]

abbrev include3773 : String := "obligatory tenth"

theorem textualCase  :
    ((words.drop 0).take 5 = ["אדרבה", "חובתו", "הוה", "ליה", "לרבויי"]) ∧
    (include3773 = "obligatory tenth") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["שכן", "עשרון", "חובה", "הנך", "נפישן"]) ∧
    (include3773 = "obligatory tenth") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ObligatoryTenthMore
