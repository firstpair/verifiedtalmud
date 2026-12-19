import VerifiedTalmud.Catalog
/-! 59b:1. The flag says whether it is nearest. For peace. -/
namespace Talmud.CisternNearestFillsFirst
open Catalog

def words : List String := ["בור", "שהוא", "קרוב", "לאמה", "מתמלא", "ראשון", "מפני", "דרכי", "שלום"]

abbrev first3643 (nearest : Bool) : Bool := nearest

theorem textualCase  :
    ((words.drop 0).take 6 = ["בור", "שהוא", "קרוב", "לאמה", "מתמלא", "ראשון"]) ∧
    (first3643 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["מפני", "דרכי", "שלום"]) ∧
    (first3643 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CisternNearestFillsFirst
