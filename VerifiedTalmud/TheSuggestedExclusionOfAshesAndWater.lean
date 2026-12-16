import VerifiedTalmud.Catalog
/-! 42a:14. In the discussion of attention during the rite, keep slaughter and burning fixed as required. The tentative exclusion would dispense with attention at both gathering and filling. The reply on 42b reads the safeguarding clause to require attention at both stages. No assignment meets both the proposal and that reading. -/
namespace Talmud.TheSuggestedExclusionOfAshesAndWater
open Catalog

def words : List String := ["למעוטי", "מאי", "אילימא", "למעוטי", "אסיפת", "אפרה", "ומילוי", "מים", "לקידוש"]

abbrev exclude965 (ashes water : Bool) := !ashes && !water
abbrev keep965 (ashes water : Bool) := ashes && water

theorem textualCase (a w : Bool) :
    ((words.drop 0).take 9 = ["למעוטי", "מאי", "אילימא", "למעוטי", "אסיפת", "אפרה", "ומילוי", "מים", "לקידוש"]) ∧
    (exclude965 a w = true ↔ a = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (a w : Bool) :
    ((words.drop 4).take 5 = ["אסיפת", "אפרה", "ומילוי", "מים", "לקידוש"]) ∧
    (keep965 a w = true → exclude965 a w = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

end Talmud.TheSuggestedExclusionOfAshesAndWater
