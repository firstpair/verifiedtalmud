import VerifiedTalmud.Catalog
/-! 65a:21–22. The first flag marks Beit Hillel’s view, the second that she had been fully married to him. Beit Shammai say she does not need one; Beit Hillel say she does. The flags are as before. Both agree that a woman divorced after betrothal alone needs no second bill, since he is not familiar with her. -/
namespace Talmud.SecondBillAfterTheInn
open Catalog

def paragraph21 : List String := ["איתיביה", "המגרש", "את", "אשתו", "ולנה", "עמו", "בפונדקי", "ב\"ש", "אומרים", "אינה", "צריכה", "הימנו", "גט", "שני", "וב\"ה", "אומרים", "צריכה", "הימנו", "גט", "שני", "היכי", "דמי", "אי", "דאיכא", "עדים", "מאי", "טעמייהו", "דב\"ש", "ואי", "דליכא", "עדים", "מאי", "טעמייהו", "דבית", "הלל", "אלא", "לאו", "בעד", "אחד"]
def paragraph22 : List String := ["וליטעמיך", "אימא", "סיפא", "ומודים", "בנתגרשה", "מן", "האירוסין", "שאין", "צריכה", "הימנו", "גט", "שני", "מפני", "שאין", "לבו", "גס", "בה", "ואי", "סלקא", "דעתך", "עד", "אחד", "מהימן", "מה", "לי", "מן", "האירוסין", "מה", "לי", "מן", "הנשואין"]

def words : List String := paragraph21 ++ paragraph22
abbrev secondGet (followsHillel fullyMarried : Bool) : Bool := followsHillel && fullyMarried

theorem textualCase (m : Bool) :
    ((words.drop 14).take 6 = ["וב\"ה", "אומרים", "צריכה", "הימנו", "גט", "שני"]) ∧
    (secondGet false m = false ∧ secondGet true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h : Bool) :
    ((words.drop 42).take 9 = ["ומודים", "בנתגרשה", "מן", "האירוסין", "שאין", "צריכה", "הימנו", "גט", "שני"]) ∧
    (secondGet h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SecondBillAfterTheInn
