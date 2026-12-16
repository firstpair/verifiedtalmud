import VerifiedTalmud.Catalog
/-! 35a:1. The proposal would waive the oath for a widow collecting from orphans to help her remarry. The flags isolate this oath requirement. The Mishnah retains the ordinary oath condition for this claimant in the discussion begun on 34b. -/
namespace Talmud.TheProposedExceptionForAWidow
open Catalog

def words : List String := ["משום", "חינא", "אקילו", "רבנן", "גבה", "קא", "משמע", "לן:"]

abbrev collect608 (exception widow oath : Bool) := oath || (exception && widow)

theorem textualCase (w o : Bool) :
    ((words.drop 0).take 5 = ["משום", "חינא", "אקילו", "רבנן", "גבה"]) ∧
    (collect608 true w o ≠ collect608 false w o ↔ w = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 5).take 3 = ["קא", "משמע", "לן:"]) ∧
    (collect608 false true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheProposedExceptionForAWidow
