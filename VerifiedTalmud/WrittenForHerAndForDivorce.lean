import VerifiedTalmud.Catalog
/-! 24b:7–9. The flags mark that the document was written for the sake of divorce and for this particular woman. A document not written for divorce is excluded. A bill written for divorce must also be written for this wife; one written for the other wife with the same name is invalid. -/
namespace Talmud.WrittenForHerAndForDivorce
open Catalog

def paragraph7 : List String := ["מאי", "טעמא", "אי", "כתב", "ונתן", "ספר", "כריתות", "בידה", "הוה", "אמינא", "למעוטי", "האיך", "קמא", "דלא", "עביד", "לשום", "כריתות", "אבל", "כתב", "לגרש", "את", "אשתו", "ונמלך", "דעביד", "לשום", "כריתות", "אימא", "כשר", "כתב", "רחמנא", "(דברים", "כד,", "א)", "וכתב"]
def paragraph8 : List String := ["אי", "כתב", "רחמנא", "וכתב", "הוה", "אמינא", "למעוטי", "האי", "דלא", "איהו", "קא", "כתיב", "לה", "אבל", "יש", "לו", "שתי", "נשים", "דאיהו", "קא", "כתיב", "לה", "אימא", "כשר", "כתב", "רחמנא", "(דברים", "כד,", "א)", "לה", "לשמה"]
def paragraph9 : List String := ["וסיפא", "למה", "לי", "הא", "קא", "משמע", "לן", "דאין", "ברירה:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev valid (forDivorce forHer : Bool) : Bool := forDivorce && forHer

theorem textualCase (h : Bool) :
    ((words.drop 4).take 4 = ["ונתן", "ספר", "כריתות", "בידה"]) ∧
    (valid false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 63).take 2 = ["לה", "לשמה"]) ∧
    (valid true false = false ∧ valid true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WrittenForHerAndForDivorce
