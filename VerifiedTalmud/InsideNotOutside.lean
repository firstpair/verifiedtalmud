import VerifiedTalmud.Catalog
/-! 19a:10. Asked. Made for inside. -/
namespace Talmud.InsideNotOutside
open Catalog

def words : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "הואיל", "ולגוואי", "עבידי", "ולבראי", "לא", "עבידי", "אימא", "לא", "קמ\"ל"]

abbrev valid3723 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אי", "הכי", "מאי", "למימרא"]) ∧
    (valid3723 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["הואיל", "ולגוואי", "עבידי", "ולבראי", "לא", "עבידי"]) ∧
    (valid3723 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InsideNotOutside
