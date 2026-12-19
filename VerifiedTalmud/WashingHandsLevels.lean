import VerifiedTalmud.Catalog
/-! 18b:1. The flag says whether for sin water. Immerse. -/
namespace Talmud.WashingHandsLevels
open Catalog

def words : List String := ["מתני׳", "נוטלין", "לידים", "לחולין", "ולמעשר", "ולתרומה", "ולקודש", "מטבילין", "ולחטאת", "אם", "נטמאו", "ידיו", "נטמא", "גופו"]

abbrev immersion5350 (sinOffering : Bool) : Bool := sinOffering

theorem textualCase  :
    ((words.drop 1).take 5 = ["נוטלין", "לידים", "לחולין", "ולמעשר", "ולתרומה"]) ∧
    (immersion5350 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["ולקודש", "מטבילין"]) ∧
    (immersion5350 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WashingHandsLevels
