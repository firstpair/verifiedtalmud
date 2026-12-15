import VerifiedTalmud.Catalog
/-! 54a:12. Each coordinate denotes survival, first in the observed case and then under the condition posited in the reply. The response supplies a traditional conditional premise. The proof tests its logical consequence alone. -/
namespace Talmud.ObservedDeathAndTheCounterfactualReply
open Catalog

def words : List String := ["והא", "קא", "חזינן", "דקא", "מתה", "גמירי", "דאי", "בדרי", "לה", "סמא", "חייא:"]

abbrev outcome56 (observed conditional : Bool) := (observed,conditional)
abbrev observation56 (r : Bool × Bool) := r.1

theorem textualCase  :
    ((words.drop 0).take 5 = ["והא", "קא", "חזינן", "דקא", "מתה"]) ∧
    (observation56 (outcome56 false true) = observation56 (outcome56 false false) ∧ outcome56 false true ≠ outcome56 false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 5).take 6 = ["גמירי", "דאי", "בדרי", "לה", "סמא", "חייא:"]) ∧
    ((outcome56 false c).2 = true → outcome56 false c ≠ (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ObservedDeathAndTheCounterfactualReply
