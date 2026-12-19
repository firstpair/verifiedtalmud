import VerifiedTalmud.Catalog
/-! 133b:10. Good. Nothing. -/
namespace Talmud.NothingToLearn
open Catalog

def words : List String := ["מדקא", "אמרי", "הכניס", "מכלל", "דשפיר", "עבד", "אדרבה", "מדקא", "אמרי", "הוציא", "מכלל", "דלאו", "שפיר", "עבד", "אלא", "מהא", "ליכא", "למשמע", "מינה"]

abbrev learned5132 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["מדקא", "אמרי", "הכניס", "מכלל", "דשפיר", "עבד"]) ∧
    (learned5132 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה"]) ∧
    (learned5132 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NothingToLearn
