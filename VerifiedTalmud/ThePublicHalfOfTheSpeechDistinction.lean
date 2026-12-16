import VerifiedTalmud.Catalog
/-! 16b:1. Read with the final clause of 16a. The first coordinate marks incense and the second the robe. Private speech falls under the former. The opening of 16b assigns public speech to the robe. With the two settings exhaustive, each case selects exactly one of the two. -/
namespace Talmud.ThePublicHalfOfTheSpeechDistinction
open Catalog

def words : List String := ["הא", "בפרהסיא"]

abbrev atonement454 (openly : Bool) := (!openly, openly)

theorem textualCase  :
    ((words.drop 0).take 1 = ["הא"]) ∧
    (atonement454 false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 1).take 1 = ["בפרהסיא"]) ∧
    (atonement454 true = (false,true) ∧ (atonement454 p).1 ≠ (atonement454 p).2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePublicHalfOfTheSpeechDistinction
