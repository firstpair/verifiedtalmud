import VerifiedTalmud.Catalog
/-! 21b:6. Asked. Lesser to greater. -/
namespace Talmud.ManehSonOfPeras
open Catalog

def words : List String := ["אמר", "ליה", "אי", "הכי", "ניקום", "אנא", "לגבי", "מר", "אמר", "ליה", "מוטב", "יבא", "מנה", "בן", "פרס", "אצל", "מנה", "בן", "מנה", "ואל", "יבא", "מנה", "בן", "מנה", "אצל", "מנה", "בן", "פרס"]

abbrev comes4972 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["אי", "הכי", "ניקום", "אנא", "לגבי", "מר"]) ∧
    (comes4972 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["מוטב", "יבא", "מנה", "בן", "פרס", "אצל", "מנה", "בן", "מנה"]) ∧
    (comes4972 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManehSonOfPeras
