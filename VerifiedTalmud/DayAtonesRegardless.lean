import VerifiedTalmud.Catalog
/-! 13a:12. Asked. In any case. -/
namespace Talmud.DayAtonesRegardless
open Catalog

def words : List String := ["ורמי", "סתם", "סיפרא", "אסתם", "סיפרא", "דתניא", "יכול", "לא", "יהא", "יוה\"כ", "מכפר", "אא\"כ", "התענה", "בו", "וקראו", "מקרא", "קדש", "ולא", "עשה", "בו", "מלאכה", "לא", "התענה", "בו", "ולא", "קראו", "מקרא", "קדש", "ועשה", "בו", "מלאכה", "מנין", "ת\"ל", "(ויקרא", "כג,", "כח)", "יום", "כפורים", "הוא", "מ\"מ"]

abbrev atones4408 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 8 = ["יכול", "לא", "יהא", "יוה\"כ", "מכפר", "אא\"כ", "התענה", "בו"]) ∧
    (atones4408 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 4 = ["יום", "כפורים", "הוא", "מ\"מ"]) ∧
    (atones4408 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DayAtonesRegardless
