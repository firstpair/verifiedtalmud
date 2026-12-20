import VerifiedTalmud.Catalog
/-! 8b:8–9, 8b:13, 8b:14, 8b:15. In the two examples compare a mere direction to give with an explicit request to receive for her. On this distinction, replacing a father with another recipient leaves the answer unchanged. Rav Mari asks about benefit from rescue. With that benefit present the readings part precisely when an independent duty to save supplies a possible objection. Both readings are retained. Here the text accepts the reply that the giver also owes assistance. Even assuming benefit through the dependent, this ground blocks the proposed inference. Rav Ḥama’s answer distinguishes asking to be given the item from accepting the betrothal condition. Repeating the request without accepting it leaves assent unestablished. -/
namespace Talmud.DeliveryToOthersAndAnAmbiguousRequest
open Catalog

def paragraph8 : List String := ["התקדשי", "לי", "במנה", "תנם", "לפלוני", "אינה", "מקודשת", "על", "מנת", "שיקבלם", "לי", "מקודשת", "וצריכא"]
def paragraph9 : List String := ["דאי", "אשמעינן", "אבא", "ואביך", "התם", "הוא", "דכי", "אמרה", "על", "מנת", "שיקבלום", "לי", "הוו", "קידושין", "דסמכה", "דעתה", "עילייהו", "סברה", "עבדין", "לי", "שליחותאי", "אבל", "פלוני", "לא"]
def paragraph13 : List String := ["בההוא", "הנאה", "דקא", "מצלה", "נפשה", "מיניה", "גמרה", "ומקניא", "ליה", "נפשה", "או", "דלמא", "מצי", "אמרה", "ליה", "מדאורייתא", "חיובי", "מחייבת", "לאצולן", "תיקו"]
def paragraph14 : List String := ["התקדשי", "לי", "בככר", "תנהו", "לעני", "אינה", "מקודשת", "אפילו", "עני", "הסמוך", "עלה", "מאי", "טעמא", "אמרה", "ליה", "כי", "היכי", "דמחייבנא", "ביה", "אנא", "הכי", "מחייבת", "ביה", "את"]
def paragraph15 : List String := ["ההוא", "גברא", "דהוה", "קא", "מזבין"]
def context8bp12 : List String := ["התקדשי", "לי", "בככר", "תנהו", "לכלב", "אינה", "מקודשת", "ואם", "היה", "כלב", "שלה", "מקודשת", "בעי", "רב", "מרי", "כלב", "רץ", "אחריה", "מהו"]
def context8bp10 : List String := ["ואי", "אשמעינן", "פלוני", "הכא", "הוא", "דכי", "אמרה", "תנם", "לפלוני", "לא", "הוו", "קידושי", "דלא", "מקרבא", "דעתה", "לגביה", "למיתבה", "ליה", "במתנה", "אבל", "אבא", "ואביך", "דמקרבא", "דעתה", "לגבייהו", "אימא", "במתנה", "יהביתיה", "ניהלייהו", "צריכא"]
def context9ap1 : List String := ["חומרי", "פתכייתא", "אתאי", "ההיא", "איתתא", "אמרה", "ליה", "הב", "לי", "חד", "שוכא", "אמר", "לה", "אי", "יהבינא", "ליך", "מיקדשת", "לי", "אמרה", "ליה", "הבה", "מיהבה", "אמר", "רב", "חמא", "כל", "הבה", "מיהבה", "לאו", "כלום", "הוא"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph13 ++ paragraph14 ++ paragraph15

def forHer (asAgent _relative : Bool) := asAgent
def rescue (benefit independentDuty acceptDutyReply : Bool) :=
  benefit && !(independentDuty && acceptDutyReply)
def assent (_asksAgain accepts : Bool) := accepts

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((context8bp12.drop 12).take 3 = ["בעי", "רב", "מרי"]) else
  if p = «rav-hama» then decide ((context9ap1.drop 22).take 3 = ["אמר", "רב", "חמא"]) else
  false

theorem recipient (a r : Bool) :
    ((context8bp10.drop 19).take 6 = ["אבל", "אבא", "ואביך", "דמקרבא", "דעתה", "לגבייהו"] ∧
     (words.drop 3).take 9 = ["תנם", "לפלוני", "אינה", "מקודשת", "על", "מנת", "שיקבלם", "לי", "מקודשת"] ∧
     (words.drop 27).take 7 = ["דסמכה", "דעתה", "עילייהו", "סברה", "עבדין", "לי", "שליחותאי"]) ∧
    (forHer a true = forHer a false ∧ forHer true r ≠ forHer false r) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem rescueQuestion (d : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (context8bp12.drop 15).take 4 = ["כלב", "רץ", "אחריה", "מהו"] ∧
     (words.drop 37).take 6 = ["בההוא", "הנאה", "דקא", "מצלה", "נפשה", "מיניה"] ∧
     (words.drop 52).take 5 = ["מדאורייתא", "חיובי", "מחייבת", "לאצולן", "תיקו"]) ∧
    (rescue true d false ≠ rescue true d true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem poorPerson (b : Bool) :
    ((words.drop 60).take 8 = ["תנהו", "לעני", "אינה", "מקודשת", "אפילו", "עני", "הסמוך", "עלה"] ∧
     (words.drop 77).take 4 = ["הכי", "מחייבת", "ביה", "את"]) ∧
    (rescue b true true = false ∧ rescue b false true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem beads (a : Bool) :
    (inPassage «rav-hama» = true ∧
     (context9ap1.drop 18).take 4 = ["אמרה", "ליה", "הבה", "מיהבה"] ∧
     (words.drop 81).take 5 = ["ההוא", "גברא", "דהוה", "קא", "מזבין"]) ∧
    (assent true a = assent false a ∧ assent true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DeliveryToOthersAndAnAmbiguousRequest
