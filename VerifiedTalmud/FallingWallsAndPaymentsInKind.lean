import VerifiedTalmud.Catalog
/-! 118a:5, 118a:6, 118a:9–10, 118a:11. Use Rabbi Yoḥanan’s period and number days from one. Under the earlier distinction a fall during the allowed days is exempt. Day thirty-one is the first day after that period. Use the answer to the challenge from Rabbi Yosei bar Ḥanina. Evasive words need not manifest intent to convey. Removal after acceptance supplies a basis independently of that disputed intent. If only the case without a wage debt were known, a supposed wage exception and the uniform rule would agree there. Their disagreement explains the need for the laborer case. A theory protecting only an agreed wage substitute fits the hay case but would allow withdrawal for the stones. The uniform prohibition after effective acceptance excludes just that possibility. -/
namespace Talmud.FallingWallsAndPaymentsInKind
open Catalog

def paragraph5 : List String := ["נתנו", "לו", "זמן:", "וכמה", "זמן", "ב\"ד", "א\"ר", "יוחנן", "שלשים", "יום:"]
def paragraph6 : List String := ["מי", "שהיה", "כותלו", "כו':", "הא", "מדקתני", "סיפא", "הילך", "יציאותיך", "מכלל", "דפנינהו", "עסקינן", "טעמא", "דפנינהו", "הא", "לא", "פנינהו", "לא"]
def paragraph9 : List String := ["השוכר", "לעשות", "עמו", "בתבן", "כו':", "וצריכא"]
def paragraph10 : List String := ["דאי", "אשמועינן", "להך", "קמייתא", "דכי", "קאמר", "ליה", "הגיעוך", "אין", "שומעין", "לו", "משום", "דלית", "ליה", "אגרא", "גביה", "אבל", "הכא", "דאית", "ליה", "אגרא", "גביה", "אימא", "שומעין", "לו", "דאמרי", "אינשי", "ממרי", "רשותיך", "פארי", "אפרע"]
def paragraph11 : List String := ["ואי", "אשמועינן", "הכא", "הכא", "שמשקבל", "עליו", "אין", "שומעין", "לו", "משום", "דאית", "ליה", "אגרא", "גביה", "אבל", "הכא", "דלית", "ליה", "אגרא", "גביה", "אימא", "שומעין", "לו", "צריכא:"]
def context118ap7 : List String := ["אמאי", "ותקנה", "ליה", "שדהו", "דאמר", "ר'", "יוסי", "בר'", "חנינא", "חצירו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו"]
def context117bp15 : List String := ["הכותל", "והאילן", "שנפלו", "לרשות", "הרבים", "והזיקו", "פטור", "מלשלם", "נתנו", "לו", "זמן", "לקוץ", "את", "האילן", "ולסתור", "את", "הכותל", "ונפלו", "בתוך", "הזמן", "פטור", "לאחר", "הזמן", "חייב"]
def context118ap8 : List String := ["ה\"מ", "היכא", "דקא", "מיכוין", "לאקנויי", "ליה", "אבל", "הכא", "אישתמוטי", "הוא", "דקא", "מישתמיט", "ליה:"]
def context118ap1 : List String := ["הגיעוך", "אין", "שומעין", "לו", "משקבל", "עליו", "אמר", "לו", "הילך", "את", "יציאותיך", "ואני", "אטול", "את", "שלי", "אין", "שומעין", "לו"]
def context118ap2 : List String := ["השוכר", "את", "הפועל", "לעשות", "עמו", "בתבן", "ובקש", "ואמר", "לו", "תן", "לי", "שכרי", "ואמר", "לו", "טול", "מה", "שעשית", "בשכרך", "אין", "שומעין", "לו", "משקבל", "עליו", "ואמר", "לו", "הילך", "שכרך", "ואני", "אטול", "את", "שלי", "אין", "שומעין", "לו:"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph9 ++ paragraph10 ++ paragraph11

def expired (day : Nat) := 30 < day
def secured (removed intendsTransfer : Bool) := removed || intendsTransfer
def forced (wage wageException : Bool) := wage && wageException
def retract (wage accepted onlyWages : Bool) := !accepted || (onlyWages && !wage)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context118ap7.drop 6).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem court (d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context117bp15.drop 17).take 7 = ["ונפלו", "בתוך", "הזמן", "פטור", "לאחר", "הזמן", "חייב"] ∧
     (words.drop 3).take 7 = ["וכמה", "זמן", "ב\"ד", "א\"ר", "יוחנן", "שלשים", "יום:"]) ∧
    ((expired d ↔ 31 ≤ d) ∧ ¬expired 30 ∧ expired 31) := by
  refine ⟨by decide, ?_⟩
  unfold expired
  omega

theorem stones (intent : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (context118ap8.drop 8).take 5 = ["אישתמוטי", "הוא", "דקא", "מישתמיט", "ליה:"] ∧
     (words.drop 22).take 6 = ["טעמא", "דפנינהו", "הא", "לא", "פנינהו", "לא"]) ∧
    (secured true intent ≠ secured false intent ↔ intent = false) := by
  refine ⟨by decide, ?_⟩
  cases intent <;> decide

theorem firstDirection (wages : Bool) :
    ((context118ap1.drop 0).take 4 = ["הגיעוך", "אין", "שומעין", "לו"] ∧
     (context118ap2.drop 14).take 7 = ["טול", "מה", "שעשית", "בשכרך", "אין", "שומעין", "לו"] ∧
     (words.drop 28).take 6 = ["השוכר", "לעשות", "עמו", "בתבן", "כו':", "וצריכא"] ∧
     (words.drop 50).take 9 = ["אבל", "הכא", "דאית", "ליה", "אגרא", "גביה", "אימא", "שומעין", "לו"]) ∧
    (forced wages true ≠ forced wages false ↔ wages = true) := by
  refine ⟨by decide, ?_⟩
  cases wages <;> decide

theorem otherDirection (wages : Bool) :
    ((context118ap1.drop 0).take 4 = ["הגיעוך", "אין", "שומעין", "לו"] ∧
     (context118ap2.drop 14).take 7 = ["טול", "מה", "שעשית", "בשכרך", "אין", "שומעין", "לו"] ∧
     (words.drop 69).take 10 = ["שמשקבל", "עליו", "אין", "שומעין", "לו", "משום", "דאית", "ליה", "אגרא", "גביה"] ∧
     (words.drop 79).take 9 = ["אבל", "הכא", "דלית", "ליה", "אגרא", "גביה", "אימא", "שומעין", "לו"]) ∧
    (retract wages true true ≠ retract wages true false ↔ wages = false) := by
  refine ⟨by decide, ?_⟩
  cases wages <;> decide

end Talmud.FallingWallsAndPaymentsInKind
