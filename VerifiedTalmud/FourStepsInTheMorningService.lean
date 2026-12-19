import VerifiedTalmud.Catalog
/-! 33a:5–10. Abaye gives the order according to Abba Shaul. The greater scope of atonement favors the large pile. The alternative reply removes exclusivity of the other pile as a source for the inner service. The repeated “upon it” presupposes the second pile. The logs count as preparation, with the fallback explained again by Rav Ashi at 33a:11. Treat each priority as a strict precedence of numbered steps. -/
namespace Talmud.FourStepsInTheMorningService
open Catalog

def paragraph5 : List String := ["אמר", "מר", "מערכה", "גדולה", "קודמת", "למערכה", "שניה", "של", "קטורת", "מנא", "לן", "דתניא", "(ויקרא", "ו,", "ב)", "היא", "העולה", "על", "מוקדה", "על", "המזבח", "כל", "הלילה", "זו", "מערכה", "גדול'", "ואש", "המזבח", "תוקד", "בו", "זו", "מערכה", "שניה", "של", "קטורת"]
def paragraph6 : List String := ["ואיפוך", "אנא", "מסתברא", "מערכה", "גדולה", "עדיפא", "שכן", "כפרתה", "מרובה"]
def paragraph7 : List String := ["אדרבה", "מערכה", "שניה", "עדיפא", "שכן", "מכניסין", "ממנה", "לפנים", "אפי'", "הכי", "כפרתה", "מרובה", "עדיפא", "ואיבעית", "אימא", "אי", "לא", "משכח", "עצים", "למערכה", "שניה", "מי", "לא", "מעייל", "ממערכה", "גדולה"]
def paragraph8 : List String := ["מערכה", "שניה", "של", "קטורת", "קודמת", "לסידור", "שני", "גזירי", "עצים", "מנא", "לן", "דכתיב", "(ויקרא", "ו,", "ה)", "ובער", "עליה", "הכהן", "עצים", "בבקר", "בבקר", "עליה", "ולא", "על", "חברתה", "מכלל", "דאיתא", "לחברתה"]
def paragraph9 : List String := ["והאי", "עליה", "מיבעי", "ליה", "לגופיה", "תרי", "עליה", "כתיבי"]
def paragraph10 : List String := ["סידור", "שני", "גזירי", "עצים", "קודם", "לדישון", "מזבח", "הפנימי", "אע\"ג", "דהכא", "כתיב", "בבקר", "בבקר", "והכא", "כתיב", "בבקר", "בבקר", "אפי'", "הכי", "מכשיר", "עדיף", "מכשיר", "מאי", "ניהו", "שני", "גזירי", "עצים", "והא", "אמרת", "שני", "גזירי", "עצים", "למערכה", "גדולה", "אזלי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context33ap2 : List String := ["אביי", "מסדר", "מערכה", "משמיה", "דגמרא", "ואליבא", "דאבא", "שאול", "מערכה", "גדולה", "קודמת", "למערכה", "שניה", "של", "קטורת", "מערכה", "שניה", "של", "קטורת", "קודמת", "לסידור", "שני", "גזירי", "עצים", "וסידור", "שני", "גזירי", "עצים", "קודם", "לדישון", "מזבח", "הפנימי", "ודישון", "מזבח", "הפנימי", "קודם", "להטבת", "חמש", "נרות"]
def context33ap11 : List String := ["אמר", "רבי", "ירמיה", "שום", "עצים", "רבינא", "אמר", "הואיל", "והתחיל", "במערכה", "גומר", "רב", "אשי", "אמר", "אי", "לא", "משכח", "עצים", "למערכה", "שניה", "מי", "לא", "מעייל", "ממערכה", "גדולה"]
def suppliesIncense (main secondary : Bool) := secondary || main
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context33ap2.drop 0).take 3 = ["אביי", "מסדר", "מערכה"]) else
  if p = «abba-shaul» then decide ((context33ap2.drop 5).take 3 = ["ואליבא", "דאבא", "שאול"]) else
  if p = «rav-ashi» then decide ((context33ap11.drop 11).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (second : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 2).take 7 = ["מערכה", "גדולה", "קודמת", "למערכה", "שניה", "של", "קטורת"] ∧
     (words.drop 41).take 3 = ["שכן", "כפרתה", "מרובה"] ∧
     (words.drop 48).take 4 = ["שכן", "מכניסין", "ממנה", "לפנים"] ∧
     (words.drop 59).take 11 = ["אי", "לא", "משכח", "עצים", "למערכה", "שניה", "מי", "לא", "מעייל", "ממערכה", "גדולה"]) ∧
    (suppliesIncense true second = true ∧ (suppliesIncense false second = true ↔ second = true)) := by
  refine ⟨by decide, ?_⟩
  cases second <;> decide

theorem consequence (main incense logs cleaning : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 70).take 9 = ["מערכה", "שניה", "של", "קטורת", "קודמת", "לסידור", "שני", "גזירי", "עצים"] ∧
     (words.drop 91).take 4 = ["עליה", "ולא", "על", "חברתה"] ∧
     (words.drop 103).take 3 = ["תרי", "עליה", "כתיבי"] ∧
     (words.drop 106).take 8 = ["סידור", "שני", "גזירי", "עצים", "קודם", "לדישון", "מזבח", "הפנימי"] ∧
     (words.drop 125).take 2 = ["מכשיר", "עדיף"]) ∧
    (((context33ap11.drop 14).take 11 = ["אי", "לא", "משכח", "עצים", "למערכה", "שניה", "מי", "לא", "מעייל", "ממערכה", "גדולה"]) ∧ (main < incense → incense < logs → logs < cleaning → main + 3 ≤ cleaning)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourStepsInTheMorningService
