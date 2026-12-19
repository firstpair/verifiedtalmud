import VerifiedTalmud.Catalog
/-! 15b:16. The flag says whether attached later; valid. Invalid. -/
namespace Talmud.AttachedFromOutsetInvalid
open Catalog

def words : List String := ["ומנא", "תימרא", "דשני", "לן", "בין", "מחובר", "מעיקרו", "לתלוש", "ולבסוף", "חיברו", "דתניא", "השוחט", "במוכני", "שחיטתו", "כשרה", "במחובר", "לקרקע", "שחיטתו", "כשרה", "נעץ", "סכין", "בכותל", "ושחט", "בה", "שחיטתו", "כשרה", "היה", "צור", "יוצא", "מן", "הכותל", "או", "קנה", "עולה", "מאליו", "ושחט", "בו", "שחיטתו", "פסולה"]

abbrev valid4723 (attachedLater : Bool) : Bool := attachedLater

theorem textualCase  :
    ((words.drop 19).take 7 = ["נעץ", "סכין", "בכותל", "ושחט", "בה", "שחיטתו", "כשרה"]) ∧
    (valid4723 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 8 = ["או", "קנה", "עולה", "מאליו", "ושחט", "בו", "שחיטתו", "פסולה"]) ∧
    (valid4723 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AttachedFromOutsetInvalid
