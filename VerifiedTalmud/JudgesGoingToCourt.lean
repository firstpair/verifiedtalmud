import VerifiedTalmud.Catalog
/-! 7b:10–13. Let o and i measure what he has on leaving home and on returning, in one unit. Subtraction is truncated at zero. Count each implement named in the list once. Bar Kappara’s rule of deliberation is quoted from the preceding paragraph. -/
namespace Talmud.JudgesGoingToCourt
open Catalog

def paragraph10 : List String := ["רב", "כי", "הוה", "אתי", "לבי", "דינא", "אמר", "הכי", "ברעות", "נפשיה", "לקטלא", "נפיק", "וצבי", "ביתיה", "לית", "הוא", "עביד", "וריקן", "לביתיה", "עייל", "ולואי", "שתהא", "ביאה", "כיציאה"]
def paragraph11 : List String := ["כי", "הוי", "חזי", "אמבוהא", "(דספרי)", "אבתריה", "אמר", "(איוב", "כ,", "ו)", "אם", "יעלה", "לשמים", "שיאו", "[וגו']", "כגללו", "לנצח", "יאבד", "(וגו')", "מר", "זוטרא", "חסידא", "כי", "הוו", "מכתפי", "ליה", "בשבתא", "דריגלא", "אמר", "הכי", "(משלי", "כז,", "כד)", "כי", "לא", "לעולם", "חוסן", "ואם", "נזר", "לדור", "ודור"]
def paragraph12 : List String := ["דרש", "בר", "קפרא", "מנא", "הא", "מילתא", "דאמרו", "רבנן", "הוו", "מתונין", "בדין", "דכתיב", "(שמות", "כ,", "כו)", "לא", "תעלה", "במעלות", "וסמיך", "ליה", "(שמות", "כא,", "א)", "ואלה", "המשפטים", "אמר", "ר'", "אליעזר", "מניין", "לדיין", "שלא", "יפסע", "על", "ראשי", "עם", "קודש", "שנא'", "לא", "תעלה", "במעלות", "וסמיך", "ליה", "ואלה", "המשפטים"]
def paragraph13 : List String := ["אשר", "תשים", "אשר", "תלמדם", "מיבעי", "ליה", "אמר", "רבי", "ירמיה", "ואיתימא", "רבי", "חייא", "בר", "אבא", "אלו", "כלי", "הדיינין", "רב", "הונא", "כי", "הוה", "נפק", "לדינא", "אמר", "הכי", "אפיקו", "לי", "מאני", "חנותאי", "מקל", "ורצועה", "ושופרא", "וסנדלא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "כי", "הוה"]) else
  if p = «mar-zutra-the-pious» then decide ((words.drop 44).take 2 = ["זוטרא", "חסידא"]) else
  if p = «bar-kappara» then decide ((words.drop 67).take 1 = ["קפרא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 117).take 1 = ["ירמיה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 120).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rav-huna» then decide ((words.drop 126).take 3 = ["רב", "הונא", "כי"]) else
  false

theorem textualCase (o i : Nat) :
    (inPassage «rav» = true ∧
     inPassage «mar-zutra-the-pious» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 20).take 4 = ["ולואי", "שתהא", "ביאה", "כיציאה"]) ∧
    (i = o → i - o = 0 ∧ o - i = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «mar-zutra-the-pious» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 73).take 3 = ["הוו", "מתונין", "בדין"] ∧
     (words.drop 138).take 4 = ["מקל", "ורצועה", "ושופרא", "וסנדלא"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JudgesGoingToCourt
