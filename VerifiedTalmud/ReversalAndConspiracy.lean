import VerifiedTalmud.Catalog
/-! 74a:1–2. Both. Pay eye. -/
namespace Talmud.ReversalAndConspiracy
open Catalog

def paragraph1 : List String := ["מדסיפא", "במיפך", "והזמה", "רישא", "נמי", "במיפך", "והזמה"]
def paragraph2 : List String := ["דקתני", "סיפא", "מעידנו", "את", "איש", "פלוני", "שהפיל", "את", "שן", "עבדו", "וסימא", "את", "עינו", "שהרי", "העבד", "אומר", "כן", "ונמצאו", "זוממין", "משלמין", "דמי", "עין", "לרב"]

def words : List String := paragraph1 ++ paragraph2
abbrev conspiring5548 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["מדסיפא", "במיפך", "והזמה", "רישא", "נמי", "במיפך", "והזמה"]) ∧
    (conspiring5548 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["ונמצאו", "זוממין", "משלמין", "דמי", "עין", "לרב"]) ∧
    (conspiring5548 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversalAndConspiracy
