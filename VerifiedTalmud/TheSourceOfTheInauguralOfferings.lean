import VerifiedTalmud.Catalog
/-! 3b:1. Following the comparison on 3a, true means privately supplied. The Day of Atonement offerings match the privately supplied inauguration offerings and communal ones fail this comparison. Reversing the reading reverses the comparison for every candidate. This is the question about the proposed distinction, before any further answer. -/
namespace Talmud.TheSourceOfTheInauguralOfferings
open Catalog

def words : List String := ["ועשה", "לך", "משלך", "אלא", "למ\"ד", "משל", "צבור", "מאי", "איכא", "למימר"]

abbrev same958 (inaugural candidate : Bool) := inaugural = candidate

theorem textualCase (c : Bool) :
    ((words.drop 0).take 3 = ["ועשה", "לך", "משלך"]) ∧
    (same958 true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 3).take 7 = ["אלא", "למ\"ד", "משל", "צבור", "מאי", "איכא", "למימר"]) ∧
    (same958 false c ↔ ¬ same958 true c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheSourceOfTheInauguralOfferings
