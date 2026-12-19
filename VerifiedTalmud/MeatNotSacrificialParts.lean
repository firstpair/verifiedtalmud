import VerifiedTalmud.Catalog
/-! 13b:1. Asked. Cannot say. -/
namespace Talmud.MeatNotSacrificialParts
open Catalog

def words : List String := ["אבל", "הכא", "מי", "מצי", "אמר", "בשר", "אזיק", "אימורין", "לא", "אזיק"]

abbrev canSay3926 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["אבל", "הכא", "מי", "מצי", "אמר"]) ∧
    (canSay3926 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["בשר", "אזיק", "אימורין", "לא", "אזיק"]) ∧
    (canSay3926 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatNotSacrificialParts
