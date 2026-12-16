import VerifiedTalmud.Catalog
/-! 39a:1. The aligned antecedents are fish stew and pickled vegetables. The flag tracks recognizable substance of wine. Both cases involve wine. In this comparison its substance is recognizable precisely in the stew. -/
namespace Talmud.RecognizableWineInTheTwoMixtures
open Catalog

def words : List String := ["התם", "ידיע", "ממשו", "הכא", "לא", "ידיע", "ממשן:"]

abbrev wine522 (stew : Bool) := if stew then ("stew",true) else ("pickles",false)

theorem textualCase  :
    ((words.drop 0).take 7 = ["התם", "ידיע", "ממשו", "הכא", "לא", "ידיע", "ממשן:"]) ∧
    (wine522 true = ("stew",true) ∧ wine522 false = ("pickles",false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 7 = ["התם", "ידיע", "ממשו", "הכא", "לא", "ידיע", "ממשן:"]) ∧
    ((wine522 s).2 = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RecognizableWineInTheTwoMixtures
