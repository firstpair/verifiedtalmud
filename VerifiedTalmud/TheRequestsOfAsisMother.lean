import VerifiedTalmud.Catalog
/-! 31b:7. He made the jewelry and offered to look for a husband. The narrative distinguishes an offer from a completed search. His mother specified a husband as handsome as her son. This records the sequence without prescribing a response. -/
namespace Talmud.TheRequestsOfAsisMother
open Catalog

def words : List String := ["רב", "אסי", "הוה", "ליה", "ההיא", "אמא", "זקינה", "אמרה", "לי'", "בעינא", "תכשיטין", "עבד", "לה", "בעינא", "גברא", "נייעין", "לך", "בעינא", "גברא", "דשפיר", "כותך", "שבקה", "ואזל", "לארעא", "דישראל"]

abbrev reply190 (marriage likeness : Bool) := if !marriage then "made jewelry" else if likeness then "departed" else "offered to search"

theorem textualCase  :
    ((words.drop 9).take 8 = ["בעינא", "תכשיטין", "עבד", "לה", "בעינא", "גברא", "נייעין", "לך"]) ∧
    (reply190 false false = "made jewelry" ∧ reply190 true false = "offered to search") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 17).take 8 = ["בעינא", "גברא", "דשפיר", "כותך", "שבקה", "ואזל", "לארעא", "דישראל"]) ∧
    (reply190 true l = "departed" ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheRequestsOfAsisMother
