import VerifiedTalmud.Catalog
import VerifiedTalmud.FourPatternsOfAwareness
/-! 8b:1, 8b:5–6, 8b:10. Use the opening table for a person with initial awareness who learns of the offense near sunset. Deferring performance does not undo discovery. As explained in the exchange of Rabbi Zeira and Rava, suspension has a function apart from complete expiation. In the table the suspended class alone can move to the individual offering simply by acquiring missing final awareness. For events between services compare limiting the outer goat to its own class with including the inner assignment as well. The annual restriction blocks precisely this proposed addition. -/
namespace Talmud.SuspensionIsNotASecondAtonement
open Catalog

def paragraph1 : List String := ["ניתלי", "ליה", "קמ\"ל"]
def paragraph5 : List String := ["ס\"ד", "אמינא", "ניפוך", "מיפך", "אמר", "קרא", "(ויקרא", "טז,", "טז)", "לכל", "חטאתם", "מכלל", "דבני", "חטאות", "נינהו"]
def paragraph6 : List String := ["ונתכפר", "כפרה", "גמורה", "אי", "כתיב", "מחטאתם", "כדקא", "אמרת", "השתא", "דכתיב", "לכל", "חטאתם", "להנך", "דאתו", "לכלל", "חטאת"]
def paragraph10 : List String := ["ונכפר", "חיצון", "אדידיה", "ואמאי", "דעביד", "פנימי", "נפקא", "מינה", "לטומאה", "דאירעה", "בין", "זה", "לזה", "אמר", "קרא", "(שמות", "ל,", "י)", "אחת", "בשנה", "כפרה", "זו", "לא", "תהא"]
def context8ap19 : List String := ["לא", "צריכא", "דאתידע", "ליה", "סמוך", "לשקיעת", "החמה", "ס\"ד", "אמינא", "אדמייתי"]
def context8ap18 : List String := ["אמר", "מר", "יכול", "על", "כל", "טומאות", "שבקודש", "יהא", "שעיר", "זה", "מכפר", "ת\"ל", "מפשעיהם", "לכל", "חטאתם", "וגו'", "מאי", "ניהו", "יש", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף", "האי", "בר", "קרבן", "הוא"]
def context8bp7 : List String := ["וכי", "מאחר", "שאינו", "מכפר", "למה", "תולה", "אמר", "ר'", "זירא", "לומר", "שאם", "מת", "מת", "בלא", "עון", "א\"ל", "רבא", "אם", "מת", "מיתה", "ממרקת", "אלא", "אמר", "רבא", "להגן", "עליו", "מן", "היסורין:"]
def context8bp9 : List String := ["מכדי", "איתקושי", "איתקוש", "להדדי", "ונכפר", "פנימי", "אדידיה", "ואדחיצון", "ונפקא", "מינה", "להיכא", "דלא", "עבד", "חיצון", "אמר", "קרא", "(שמות", "ל,", "י)", "אחת", "כפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות"]
def context9ap1 : List String := ["אלא", "אחת", "בשנה:"]
def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph10

open FourPatternsOfAwareness
def outside (a b : Bool) := decide (response a b = .outside)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context8bp7.drop 6).take 3 = ["אמר", "ר'", "זירא"]) else
  if p = «rava» then decide ((context8bp7.drop 21).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem atSunset (delayed : Bool) :
    ((context8ap19.drop 2).take 5 = ["דאתידע", "ליה", "סמוך", "לשקיעת", "החמה"] ∧
     (context8ap18.drop 26).take 4 = ["האי", "בר", "קרבן", "הוא"] ∧
     (words.drop 0).take 3 = ["ניתלי", "ליה", "קמ\"ל"]) ∧
    (response true true ≠ .suspend ∧ (response true (!delayed) = .suspend ↔ delayed = true)) := by
  refine ⟨by decide, ?_⟩
  cases delayed <;> decide

theorem prospectiveOffering (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     (context8bp7.drop 24).take 4 = ["להגן", "עליו", "מן", "היסורין:"] ∧
     (words.drop 3).take 4 = ["ס\"ד", "אמינא", "ניפוך", "מיפך"] ∧
     (words.drop 30).take 4 = ["להנך", "דאתו", "לכלל", "חטאת"]) ∧
    (response a b = .suspend ↔ b = false ∧ response a true = .individual) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem secondChance (a b : Bool) :
    ((context8bp9.drop 20).take 7 = ["כפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות"] ∧
     (context9ap1.drop 0).take 3 = ["אלא", "אחת", "בשנה:"] ∧
     (words.drop 34).take 6 = ["ונכפר", "חיצון", "אדידיה", "ואמאי", "דעביד", "פנימי"] ∧
     (words.drop 54).take 4 = ["כפרה", "זו", "לא", "תהא"]) ∧
    (outside a b ≠ (outside a b || decide (response a b = .suspend)) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SuspensionIsNotASecondAtonement
