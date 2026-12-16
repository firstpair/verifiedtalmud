import VerifiedTalmud.Catalog
/-! 31b:12. The litigant asks for the grounds of judgment in writing and asks to receive them. Fulfillment requires both acts. A document retained by the court satisfies only the writing requirement. -/
namespace Talmud.WrittenReasonsAtALitigantsRequest
open Catalog

def words : List String := ["ואם", "אמר", "כתבו", "ותנו", "לי", "מאיזה", "טעם", "דנתוני", "כותבין", "ונותנין", "לו"]

abbrev fulfilled116 (written delivered : Bool) := written = true ∧ delivered = true

theorem textualCase (w d : Bool) :
    ((words.drop 0).take 8 = ["ואם", "אמר", "כתבו", "ותנו", "לי", "מאיזה", "טעם", "דנתוני"] ∧
     (words.drop 8).take 3 = ["כותבין", "ונותנין", "לו"]) ∧
    (fulfilled116 w d ↔ (w && d) = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence  :
    ((words.drop 8).take 3 = ["כותבין", "ונותנין", "לו"]) ∧
    (¬ fulfilled116 true false ∧ fulfilled116 true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WrittenReasonsAtALitigantsRequest
