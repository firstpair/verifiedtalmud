import VerifiedTalmud.Catalog
/-! 77a:10–11. The first flag says it landed in her house or courtyard, the second in her lap or basket. In his house or courtyard she is not divorced, even if he is with her in bed. Read literally only her hand counts; “and he shall give” from any place adds her roof, courtyard and enclosure, three more. -/
namespace Talmud.BillOfDivorceThrownToHerDomain
open Catalog

def paragraph10 : List String := ["מתני׳", "הזורק", "גט", "לאשתו", "והיא", "בתוך", "ביתה", "או", "בתוך", "חצרה", "הרי", "זו", "מגורשת", "זרקו", "לה", "בתוך", "ביתו", "או", "בתוך", "חצרו", "אפילו", "הוא", "עמה", "במטה", "אינה", "מגורשת", "לתוך", "חיקה", "או", "לתוך", "קלתה", "הרי", "זו", "מגורשת:"]
def paragraph11 : List String := ["גמ׳", "מנא", "הני", "מילי", "דתנו", "רבנן", "(דברים", "כד,", "א)", "ונתן", "בידה", "אין", "לי", "אלא", "ידה", "גגה", "חצרה", "וקרפיפה", "מנין", "ת\"ל", "ונתן", "מכל", "מקום"]

def words : List String := paragraph10 ++ paragraph11
abbrev divorcedByThrow (herDomain onHerPerson : Bool) := herDomain || onHerPerson
abbrev acquiringPlaces (handOnly : Bool) : Nat := if handOnly then 1 else 4

theorem textualCase (h b : Bool) :
    ((words.drop 20).take 6 = ["אפילו", "הוא", "עמה", "במטה", "אינה", "מגורשת"]) ∧
    (divorcedByThrow h b = false ↔ h = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

theorem consequence  :
    ((words.drop 45).take 8 = ["אין", "לי", "אלא", "ידה", "גגה", "חצרה", "וקרפיפה", "מנין"]) ∧
    (acquiringPlaces false - acquiringPlaces true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BillOfDivorceThrownToHerDomain
