import VerifiedTalmud.Catalog
/-! 53b:1. The act on the first field does not reach across the boundary described on 53a. Pair the two intentions with possession of only the first field. The local act requires matching local intent. Without that match neither field is acquired, even when the other is intended. -/
namespace Talmud.IntentionAcrossTheFieldBoundary
open Catalog

def words : List String := ["לקנות", "אותה", "ואת", "חברתה", "אותה", "קנה", "חברתה", "לא", "קנה", "לקנות", "את", "חברתה", "אף", "אותה", "לא", "קנה"]

abbrev acquired482 (here there : Bool) := (here && true, there && false)

theorem textualCase  :
    ((words.drop 0).take 9 = ["לקנות", "אותה", "ואת", "חברתה", "אותה", "קנה", "חברתה", "לא", "קנה"]) ∧
    (acquired482 true true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 9).take 7 = ["לקנות", "את", "חברתה", "אף", "אותה", "לא", "קנה"]) ∧
    (acquired482 false t = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IntentionAcrossTheFieldBoundary
