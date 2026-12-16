import VerifiedTalmud.Catalog
/-! 18a:1. Track the possibility of forgiveness in the distinction drawn here. An individual loses that possibility at sentencing in this reading. Limiting the earlier distinction to an individual preserves communal recourse even after sentence. -/
namespace Talmud.TheIndividualAfterSentence
open Catalog

def words : List String := ["כאן", "קודם", "גזר", "דין", "כאן", "לאחר", "גזר", "דין", "הכא", "נמי", "ביחיד"]

abbrev possible212 (community sentenced : Bool) := community || !sentenced

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["כאן", "קודם", "גזר", "דין", "כאן", "לאחר", "גזר", "דין"]) ∧
    (possible212 false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 8).take 3 = ["הכא", "נמי", "ביחיד"]) ∧
    (possible212 true s ≠ possible212 false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheIndividualAfterSentence
