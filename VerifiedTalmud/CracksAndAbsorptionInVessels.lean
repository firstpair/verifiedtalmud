import VerifiedTalmud.Catalog
/-! 33b:13. Record the known prohibition and leave the smooth case open at this point in the discussion. Distinguish an unanswered question from a negative ruling. -/
namespace Talmud.CracksAndAbsorptionInVessels
open Catalog

def words : List String := ["כי", "אית", "בהו", "קרטופני", "לא", "תיבעי", "לך", "דודאי", "בלעי", "ואסירי", "כי", "תיבעי", "לך", "דשיעי", "מאי", "אמר"]

abbrev prohibited (cracked : Bool) : Option Bool := if cracked then some true else none

theorem textualCase (c : Bool) :
    ((words.drop 0).take 10 = ["כי", "אית", "בהו", "קרטופני", "לא", "תיבעי", "לך", "דודאי", "בלעי", "ואסירי"]) ∧
    (prohibited c = some true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 10).take 5 = ["כי", "תיבעי", "לך", "דשיעי", "מאי"]) ∧
    ((prohibited c = none ↔ c = false) ∧ prohibited c ≠ some false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CracksAndAbsorptionInVessels
