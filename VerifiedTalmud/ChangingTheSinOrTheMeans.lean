import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:6–7, 27b:8, 27b:22–23. Rav Shmuel bar Shimi explains before Rav Pappa why an animal cannot be reassigned in this way through misuse. Changing between blood and fat fails even at equal severity. Test designation alone. The proposed exception for money is met with the requirement to offer for the designated sin. Test initial permission to redirect funds, leaving aside separate consequences of misuse after the fact. The wording at the flour level lets the earlier money count even in a move from flour to birds or livestock. With nondecreasing cost, successive top-ups equal a single direct top-up. -/
namespace Talmud.ChangingTheSinOrTheMeans
open Catalog

def paragraph6 : List String := ["יכול", "לא", "יצא", "אפי'", "במעות", "שהפריש", "אפילו", "מן", "הקלה", "על", "הקלה", "או", "מן", "החמורה", "על", "החמורה", "אבל", "יוצא", "בקרבן", "שהפריש", "לעצמו", "אפילו", "מן", "החמורה", "על", "הקלה", "או", "מן", "הקלה", "על", "החמורה", "ת\"ל", "קרבנו", "על", "חטאתו", "עד", "שיהא", "לשם", "חטאת"]
def paragraph7 : List String := ["יכול", "לא", "יצא", "בקרבן", "עצמו", "בבהמה", "שהפריש", "לעצמו", "אפילו", "מן", "הקלה", "על", "הקלה", "או", "מן", "החמורה", "על", "החמורה", "שכן", "אם", "הפריש", "בהמה", "על", "החלב", "והביאה", "על", "הדם", "על", "הדם", "והביאה", "על", "החלב", "שהרי", "לא", "מעל", "ולא", "כיפר"]
def paragraph8 : List String := ["אבל", "יוצא", "במעות", "שהפריש", "לעצמו", "מן", "הקלה", "על", "הקלה", "ומן", "החמורה", "על", "החמורה", "או", "מן", "החמורה", "על", "הקלה", "ומן", "הקלה", "על", "החמורה"]
def paragraph22 : List String := ["ומ\"ט", "כתיב", "על", "חטאתו", "גבי", "עשירית", "האיפה", "דאי", "כתיב", "על", "חטאתו", "גבי", "עוף", "ה\"א", "כי", "מפריש", "מעות", "לקינו", "והעשיר", "הוא", "דמוסיף", "עליהון", "ומייתי", "כשבה", "או", "שעירה", "דתרוייהו", "מיני", "דמים", "נינהו"]
def paragraph23 : List String := ["אבל", "הפריש", "מעות", "לעשירית", "האיפה", "והעשיר", "הלין", "דמפריש", "אי", "לא", "העשיר", "טובא", "נייתי", "עוף", "ואם", "העשיר", "טובא", "נייתי", "כשבה", "או", "שעירה", "והלין", "מעות", "דאפריש", "יפלו", "לנדבה", "אהכי", "כתיב", "קרא", "בהדין", "חטאת", "בעשירות", "ודלות", "מחטאתו", "וגבי", "דלי", "דלות", "על", "חטאתו", "למדרש", "כדאמרינן"]
def context27bp10 : List String := ["מאי", "לא", "מעל", "ולא", "כיפר", "תרגמא", "רב", "שמואל", "בר", "שימי", "קמיה", "דרב", "פפא", "ה\"ק", "כיון", "דלא", "מצי", "מעיל", "כפורי", "נמי", "לא", "מכפר", "הואיל", "וכך", "לא", "מצי", "משני"]
def context27bp9 : List String := ["שכן", "אם", "הפריש", "לעצמו", "מעות", "על", "החלב", "והביאן", "על", "הדם", "על", "הדם", "והביאן", "על", "החלב", "שהרי", "מעל", "וכיפר", "ת\"ל", "קרבנו", "על", "חטאתו", "עד", "שיהא", "קרבנו", "לשם", "חטאו"]
def context27bp21 : List String := ["וה\"ק", "כי", "מפריש", "לעשירית", "האיפה", "ואדמייתי", "העשיר", "נוסיף", "עליהון", "ונייתי", "עוף", "העשיר", "נוסיף", "עליהון", "ונייתי", "כשבה", "או", "שעירה"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph22 ++ paragraph23

def designated (sameSin _sameSeverity : Bool) := sameSin
def reused (initial target : Nat) := min initial target
def supplement (initial target : Nat) := target - initial

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-shimi» then decide ((context27bp10.drop 6).take 4 = ["רב", "שמואל", "בר", "שימי"]) else
  if p = «rav-pappa» then decide ((context27bp10.drop 10).take 3 = ["קמיה", "דרב", "פפא"]) else
  false

theorem animal (s : Bool) :
    (inPassage «rav-shmuel-b-shimi» = true ∧
     inPassage «rav-pappa» = true ∧
     (context27bp10.drop 14).take 8 = ["כיון", "דלא", "מצי", "מעיל", "כפורי", "נמי", "לא", "מכפר"] ∧
     (words.drop 32).take 7 = ["קרבנו", "על", "חטאתו", "עד", "שיהא", "לשם", "חטאת"] ∧
     (words.drop 58).take 8 = ["אם", "הפריש", "בהמה", "על", "החלב", "והביאה", "על", "הדם"] ∧
     (words.drop 71).take 5 = ["שהרי", "לא", "מעל", "ולא", "כיפר"]) ∧
    (designated false s = false ∧ designated true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem money (d : Bool) :
    ((context27bp9.drop 22).take 5 = ["עד", "שיהא", "קרבנו", "לשם", "חטאו"] ∧
     (words.drop 76).take 5 = ["אבל", "יוצא", "במעות", "שהפריש", "לעצמו"] ∧
     (words.drop 89).take 9 = ["או", "מן", "החמורה", "על", "הקלה", "ומן", "הקלה", "על", "החמורה"]) ∧
    (designated d true = designated d false ∧ (designated d true ≠ true ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem upgrade (a b c : Nat) :
    ((context27bp21.drop 7).take 4 = ["נוסיף", "עליהון", "ונייתי", "עוף"] ∧
     (words.drop 112).take 5 = ["כי", "מפריש", "מעות", "לקינו", "והעשיר"] ∧
     (words.drop 128).take 6 = ["אבל", "הפריש", "מעות", "לעשירית", "האיפה", "והעשיר"] ∧
     (words.drop 154).take 3 = ["אהכי", "כתיב", "קרא"]) ∧
    (a ≤ b → b ≤ c → reused a c = a ∧ supplement a b + supplement b c = supplement a c ∧ a + supplement a c = c) := by
  refine ⟨by decide, ?_⟩
  unfold reused supplement
  omega

end Talmud.ChangingTheSinOrTheMeans
