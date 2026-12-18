import VerifiedTalmud.Catalog
/-! 69b:10. The flag says whether most of it emerged. It is buried and exempts her. -/
namespace Talmud.FirstbornCutLimbByLimb
open Catalog

def words : List String := ["מתני׳", "המבכרת", "המקשה", "לילד", "מחתך", "אבר", "אבר", "ומשליך", "לכלבים", "יצא", "רובו", "הרי", "זה", "יקבר", "ונפטרת", "מן", "הבכורה:"]

abbrev exempt2746 (mostEmerged : Bool) : Bool := mostEmerged

theorem textualCase  :
    ((words.drop 1).take 8 = ["המבכרת", "המקשה", "לילד", "מחתך", "אבר", "אבר", "ומשליך", "לכלבים"]) ∧
    (exempt2746 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["יצא", "רובו", "הרי", "זה", "יקבר", "ונפטרת", "מן", "הבכורה:"]) ∧
    (exempt2746 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornCutLimbByLimb
