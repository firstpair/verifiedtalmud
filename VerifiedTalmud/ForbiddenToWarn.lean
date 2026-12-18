import VerifiedTalmud.Catalog
/-! 2a:7. The flag says whether he warns. Our tanna forbids warning. -/
namespace Talmud.ForbiddenToWarn
open Catalog

def words : List String := ["המקנא", "דיעבד", "אין", "לכתחילה", "לא", "קסבר", "תנא", "דידן", "אסור", "לקנאות"]

abbrev ideal2974 (warn : Bool) : Bool := !warn

theorem textualCase  :
    ((words.drop 0).take 5 = ["המקנא", "דיעבד", "אין", "לכתחילה", "לא"]) ∧
    (ideal2974 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["קסבר", "תנא", "דידן", "אסור", "לקנאות"]) ∧
    (ideal2974 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForbiddenToWarn
