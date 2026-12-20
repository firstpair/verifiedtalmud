import VerifiedTalmud.Catalog
import VerifiedTalmud.WhoStandsInPlaceOfTheOwner
/-! 34a:2–3, 34a:4, 34a:5. Test the priest’s claim of exclusive ownership under the comparison with ancestral property. Only something outside the distribution rule would remain entirely his. Transfer the distribution rule considered on 25b back to the priest’s dedicated field when it leaves his possession. The difficulty precedes Rami bar Ḥama’s response. With two or more participating priests, assign one unit per share. A participant has a positive share smaller than the total. -/
namespace Talmud.TheConsecratedFieldOfAPriest
open Catalog

def paragraph2 : List String := ["תנו", "רבנן", "(ויקרא", "כז,", "כא)", "כשדה", "החרם", "לכהן", "תהיה", "אחוזתו", "מה", "תלמוד", "לאמר", "מנין", "לכהן", "שהקדיש", "שדה", "חרמו", "שלא", "יאמר", "הואיל", "ויוצא", "לכהנים", "והרי", "היא", "תחת", "ידי", "תהא", "שלי"]
def paragraph3 : List String := ["ודין", "הוא", "בשל", "אחרים", "אני", "זוכה", "בשל", "עצמי", "לא", "כל", "שכן", "תלמוד", "לאמר", "והיה", "השדה", "בצאתו", "ביובל", "קודש", "לה'", "כשדה", "החרם"]
def paragraph4 : List String := ["וכי", "מה", "למדנו", "משדה", "החרם", "מעתה", "הרי", "זה", "בא", "ללמד", "ונמצא", "למד", "מקיש", "שדה", "חרמו", "לשדה", "אחוזה", "של", "ישראל", "מה", "שדה", "אחוזה", "של", "ישראל", "יוצא", "מתחת", "ידו", "ומתחלקת", "לכהנים", "אף", "שדה", "חרמו", "יוצא", "מתחת", "ידו", "ומתחלקת", "לאחיו", "הכהנים"]
def paragraph5 : List String := ["אמר", "מר", "בשל", "אחרים", "אני", "זוכה", "מי", "דמי", "התם", "זוכה", "בעלמא", "הכא", "קא", "שקיל", "ליה"]
def context34ap6 : List String := ["אמר", "רמי", "בר", "חמא", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וכתיב", "(במדבר", "ה,", "י)", "ואיש", "את", "קדשיו", "לו", "יהיו", "הא", "נמי", "כי", "קדשיו", "דמיא"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5

def keepWhole (personal due : Bool) := !WhoStandsInPlaceOfTheOwner.distributed due personal
def share (count : Nat) := decide (0 < count)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context34ap6.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem claim (personal : Bool) :
    ((words.drop 20).take 7 = ["הואיל", "ויוצא", "לכהנים", "והרי", "היא", "תחת", "ידי"] ∧
     (words.drop 31).take 9 = ["בשל", "אחרים", "אני", "זוכה", "בשל", "עצמי", "לא", "כל", "שכן"]) ∧
    (keepWhole personal true = true ↔ personal = true) := by
  refine ⟨by decide, ?_⟩
  cases personal <;> decide

theorem returnAnalogy :
    ((words.drop 56).take 6 = ["הרי", "זה", "בא", "ללמד", "ונמצא", "למד"] ∧
     (words.drop 85).take 3 = ["ומתחלקת", "לאחיו", "הכהנים"]) ∧
    (WhoStandsInPlaceOfTheOwner.distributed true false = true ∧ keepWhole false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem shareOnly (n : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 96).take 7 = ["התם", "זוכה", "בעלמא", "הכא", "קא", "שקיל", "ליה"]) ∧
    (2 ≤ n → share n = true ∧ (1:Nat) < n) := by
  refine ⟨by decide, ?_⟩
  simp [share] <;> omega

end Talmud.TheConsecratedFieldOfAPriest
