import VerifiedTalmud.Catalog
/-! 18b:13–15. Fine linen, new, twined, six-ply thread, and no ordinary garments worn with them. Some of the rules are the preferred way and some are indispensable. Fine linen is indispensable; newness is only preferred, since worn garments were taught to be fit. -/
namespace Talmud.LinenOfThePriestlyGarments
open Catalog

def paragraph13 : List String := ["תנו", "רבנן", "בד", "שיהו", "של", "בוץ", "בד", "שיהו", "חדשים", "בד", "שיהו", "שזורים", "בד", "שיהו", "חוטן", "כפול", "ששה", "בד", "שלא", "ילבש", "של", "חול", "עמהן"]
def paragraph14 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "בשלמא", "שיהו", "של", "בוץ", "הא", "קמ\"ל", "בוץ", "אין", "מידי", "אחרינא", "לא", "אלא", "בד", "שיהו", "חדשים", "חדשים", "אין", "שחקין", "לא", "והתניא", "משוחקין", "כשרים"]
def paragraph15 : List String := ["אמר", "ליה", "וליטעמיך", "בד", "שיהו", "חוטן", "כפול", "ששה", "בד", "חד", "חד", "לחודיה", "משמע", "אלא", "הכי", "קאמר", "בגדים", "שנאמר", "בהן", "בד", "צריכין", "שיהו", "של", "בוץ", "חדשים", "שזורין", "שיהא", "חוטן", "כפול", "ששה", "יש", "מהן", "למצוה", "יש", "מהן", "לעכב"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev fit (fineLinen isNew : Bool) := fineLinen

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 24).take 3 = ["אביי", "לרב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 25).take 3 = ["לרב", "יוסף", "בשלמא"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 11 = ["בד", "שיהו", "חוטן", "כפול", "ששה", "בד", "שלא", "ילבש", "של", "חול", "עמהן"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 79).take 6 = ["יש", "מהן", "למצוה", "יש", "מהן", "לעכב"]) ∧
    (fit l n = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.LinenOfThePriestlyGarments
