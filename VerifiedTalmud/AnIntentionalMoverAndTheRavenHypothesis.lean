import VerifiedTalmud.Catalog
/-! 4b:2. Assume physical possibility in both examples. The answer rejects the raven hypothesis for lack of intention. Compare a deliberate human mover with the raven. Both are possible in the proposed comparison but the discussion entertains only the former. -/
namespace Talmud.AnIntentionalMoverAndTheRavenHypothesis
open Catalog

def words : List String := ["הכא", "נמי", "נימא", "עורב", "אתא", "ושדא", "אדם", "דבכונה", "אמרינן", "עורב", "דשלא", "בכונה", "לא", "אמרינן"]

abbrev entertain (deliberate physicallyPossible : Bool) := deliberate && physicallyPossible

theorem textualCase  :
    ((words.drop 0).take 6 = ["הכא", "נמי", "נימא", "עורב", "אתא", "ושדא"] ∧
     (words.drop 9).take 5 = ["עורב", "דשלא", "בכונה", "לא", "אמרינן"]) ∧
    (entertain false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["אדם", "דבכונה", "אמרינן", "עורב", "דשלא", "בכונה", "לא", "אמרינן"]) ∧
    (entertain true true ≠ entertain false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnIntentionalMoverAndTheRavenHypothesis
