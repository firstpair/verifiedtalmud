import VerifiedTalmud.Catalog
/-! 13b:1. The flag says whether loss exceeds the standard rate. Sold by the court. -/
namespace Talmud.BeyondTheStandardLoss
open Catalog

def words : List String := ["בכדי", "חסרונן", "אבל", "יותר", "מכדי", "חסרונן", "מוכרן", "בבית", "דין", "וכל", "שכן", "הכא", "דהא", "פסידי", "לגמרי:"]

abbrev sell3026 (beyondStandard : Bool) : Bool := beyondStandard

theorem textualCase  :
    ((words.drop 0).take 2 = ["בכדי", "חסרונן"]) ∧
    (sell3026 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["אבל", "יותר", "מכדי", "חסרונן", "מוכרן", "בבית", "דין"]) ∧
    (sell3026 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeyondTheStandardLoss
