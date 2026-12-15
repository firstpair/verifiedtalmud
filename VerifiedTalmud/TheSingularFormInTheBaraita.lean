import VerifiedTalmud.Catalog
/-! 11a:3. Model only the specific sanction discussed in the baraita and assume all its other conditions. Count parties rather than the number of sanctions. -/
namespace Talmud.TheSingularFormInTheBaraita
open Catalog

def words : List String := ["גמ׳", "מנלן", "דהיא", "לקי", "והוא", "לא", "לקי", "דתנו", "רבנן", "(ויקרא", "יט,", "כ)", "בקורת", "תהיה", "מלמד", "שהיא", "לוקה", "יכול", "שניהן", "לוקין", "תלמוד", "לומר", "תהיה", "היא", "לוקה", "והוא", "אינו", "לוקה"]

abbrev proposed (_woman : Bool) := true
abbrev restricted (woman : Bool) := woman

theorem textualCase (w : Bool) :
    ((words.drop 17).take 3 = ["יכול", "שניהן", "לוקין"] ∧
     (words.drop 20).take 8 = ["תלמוד", "לומר", "תהיה", "היא", "לוקה", "והוא", "אינו", "לוקה"]) ∧
    (proposed w ≠ restricted w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 12).take 5 = ["בקורת", "תהיה", "מלמד", "שהיא", "לוקה"] ∧
     (words.drop 23).take 5 = ["היא", "לוקה", "והוא", "אינו", "לוקה"]) ∧
    (([true, false].filter restricted).length = 1 ∧ ([true, false].filter proposed).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSingularFormInTheBaraita
