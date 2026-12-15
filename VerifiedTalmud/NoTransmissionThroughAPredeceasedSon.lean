import VerifiedTalmud.Catalog
/-! 114b:2–3. Apply the same survival condition to husband and son. Hold all other eligibility conditions fixed. The second flag denotes a qualifying subsequent succession if the son acquired the estate. -/
namespace Talmud.NoTransmissionThroughAPredeceasedSon
open Catalog

def paragraph2 : List String := ["האשה", "את", "בנה", "וכו':", "הא", "תו", "למה", "לי", "הא", "תנא", "ליה", "רישא", "האיש", "את", "אמו", "והאיש", "את", "אשתו"]
def paragraph3 : List String := ["הא", "קא", "משמע", "לן", "דאשה", "את", "בנה", "דומיא", "דאשה", "את", "בעלה", "מה", "אשה", "את", "בעלה", "אין", "הבעל", "יורש", "את", "אשתו", "בקבר", "אף", "אשה", "את", "בנה", "אין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מן", "האב"]

def words : List String := paragraph2 ++ paragraph3
abbrev transmitted (alive laterSuccession : Bool) := alive && laterSuccession

theorem textualCase (l : Bool) :
    ((words.drop 29).take 10 = ["מה", "אשה", "את", "בעלה", "אין", "הבעל", "יורש", "את", "אשתו", "בקבר"] ∧
     (words.drop 39).take 10 = ["אף", "אשה", "את", "בנה", "אין", "הבן", "יורש", "את", "אמו", "בקבר"]) ∧
    (transmitted false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 43).take 10 = ["אין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מן", "האב"]) ∧
    (transmitted true l ≠ transmitted false l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NoTransmissionThroughAPredeceasedSon
