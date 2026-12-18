import VerifiedTalmud.Catalog
/-! 55b:1. The flag says whether the property is the Temple’s. No. -/
namespace Talmud.LessThanAPeruta
open Catalog

def words : List String := ["לרבות", "פחות", "משוה", "פרוטה", "להישבון", "לקדש", "אין", "אבל", "להדיוט", "לא"]

abbrev restore2732 (temple : Bool) : Bool := temple

theorem textualCase  :
    ((words.drop 0).take 5 = ["לרבות", "פחות", "משוה", "פרוטה", "להישבון"]) ∧
    (restore2732 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["לקדש", "אין", "אבל", "להדיוט", "לא"]) ∧
    (restore2732 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LessThanAPeruta
