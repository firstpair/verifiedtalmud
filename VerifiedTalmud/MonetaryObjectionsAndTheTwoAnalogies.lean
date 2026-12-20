import VerifiedTalmud.Catalog
/-! 32a:2–3, 32a:7, 32a:8. The text separately tests compensation for humiliation or loss of standing and for pain. Once the fine is absent or waived in the proposed examples, both additional claims must still be excluded. Use code one for no warning requirement and two for no physical deed. If payment is considered harsher the first is exceptional, while the alternative ranking selects the second. The injury example instead has five heads of liability or a court exception, coded three and four. Under either ranking both cases have a feature on the same side of the comparison even though the features differ. -/
namespace Talmud.MonetaryObjectionsAndTheTwoAnalogies
open Catalog

def paragraph2 : List String := ["אחותו", "בוגרת", "נמי", "הא", "איכא", "בושת", "ופגם", "בשוטה", "והא", "איכא", "צערא", "במפותה"]
def paragraph3 : List String := ["השתא", "דאתית", "להכי", "אפי'", "תימא", "אחותו", "נערה", "ביתומה", "ומפותה"]
def paragraph7 : List String := ["מה", "לעדים", "זוממין", "שכן", "אינן", "צריכים", "התראה", "ואי", "ממונא", "לקולא", "הוא", "שכן", "לא", "עשו", "מעשה"]
def paragraph8 : List String := ["אלא", "גמר", "מתרוייהו", "מה", "הצד", "השוה", "שבהן", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "אף", "כל", "היכא", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "חמור", "ואי", "ממונא", "לקולא", "הוא", "שכן", "יש", "בהן", "צד", "הקל"]
def context32ap4 : List String := ["אלמא", "קסבר", "עולא", "כל", "היכא", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "מנא", "ליה", "לעולא", "הא", "גמר", "מחובל", "בחבירו", "מה", "חובל", "בחבירו", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "אף", "כל", "היכא", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי"]
def context32ap5 : List String := ["מה", "לחובל", "בחבירו", "שכן", "חייב", "בחמשה", "דברים", "ואי", "ממונא", "לקולא", "שכן", "הותר", "מכללו", "בבית", "דין"]
def context32ap6 : List String := ["אלא", "גמר", "מעדים", "זוממין", "מה", "עדים", "זוממין", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "אף", "כל", "היכא", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי"]
def context32ap1 : List String := ["וקיימא", "לן", "דאינו", "לוקה", "ומשלם", "אמר", "עולא", "לא", "קשיא", "כאן", "באחותו", "נערה", "כאן", "באחותו", "בוגרת"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph7 ++ paragraph8

def amountDue (fine dignity pain : Bool) := fine || dignity || pain
def exceptional (witness stringent : Bool) : Nat :=
  if witness then (if stringent then 1 else 2) else (if stringent then 3 else 4)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context32ap4.drop 1).take 2 = ["קסבר", "עולא"]) else
  false

theorem otherClaims (d p : Bool) :
    (inPassage «ulla» = true ∧
     (context32ap1.drop 9).take 6 = ["כאן", "באחותו", "נערה", "כאן", "באחותו", "בוגרת"] ∧
     (words.drop 3).take 4 = ["הא", "איכא", "בושת", "ופגם"] ∧
     (words.drop 8).take 4 = ["והא", "איכא", "צערא", "במפותה"] ∧
     (words.drop 17).take 4 = ["אחותו", "נערה", "ביתומה", "ומפותה"]) ∧
    (amountDue false d p = false ↔ d = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem witnessFeatures (s : Bool) :
    ((context32ap6.drop 0).take 4 = ["אלא", "גמר", "מעדים", "זוממין"] ∧
     (words.drop 24).take 4 = ["שכן", "אינן", "צריכים", "התראה"] ∧
     (words.drop 32).take 4 = ["שכן", "לא", "עשו", "מעשה"]) ∧
    ((exceptional true s = 1 ↔ s = true) ∧ (exceptional true s = 2 ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem pair (s : Bool) :
    (inPassage «ulla» = true ∧
     (context32ap4.drop 17).take 3 = ["גמר", "מחובל", "בחבירו"] ∧
     (context32ap5.drop 3).take 4 = ["שכן", "חייב", "בחמשה", "דברים"] ∧
     (context32ap6.drop 0).take 4 = ["אלא", "גמר", "מעדים", "זוממין"] ∧
     (words.drop 36).take 3 = ["אלא", "גמר", "מתרוייהו"] ∧
     (words.drop 66).take 5 = ["שכן", "יש", "בהן", "צד", "חמור"] ∧
     (words.drop 75).take 5 = ["שכן", "יש", "בהן", "צד", "הקל"]) ∧
    (exceptional true s ≠ exceptional false s ∧ (exceptional true s % 2 = exceptional false s % 2)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MonetaryObjectionsAndTheTwoAnalogies
