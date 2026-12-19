import VerifiedTalmud.Catalog
/-! 8b:1. Women warned. No greater chastisement. -/
namespace Talmud.NoGreaterChastisement
open Catalog

def words : List String := ["דרבנן", "אדרבנן", "נמי", "לא", "קשיא", "הכא", "טעמא", "מאי", "משום", "(יחזקאל", "כג,", "מח)", "ונוסרו", "כל", "הנשים", "התם", "אין", "לך", "ייסור", "גדול", "מזה"]

abbrev chastised3877 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 3 = ["ונוסרו", "כל", "הנשים"]) ∧
    (chastised3877 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["התם", "אין", "לך", "ייסור", "גדול", "מזה"]) ∧
    (chastised3877 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoGreaterChastisement
