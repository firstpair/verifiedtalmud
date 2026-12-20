import VerifiedTalmud.Catalog
/-! 60b:1–3, 60b:5, 60b:13–14, 60b:17–19, 60b:22–23. Oil and frankincense single out one source, and waving singles out the other. A feature supports the proposed common basis only if it survives the second comparison. Assume both sources have the same availability to rich and poor. A candidate without it lacks that shared feature, leaving room for the explicit inclusion. Once the handful is shared, model Rabbi Shimon’s further objection by requiring comparable frequency as well. Rabbi Yehuda responds with the annual omer as against contingent occasions. Take distinct kinds from the fixed list, excluding an additional voluntary barley type. Model a nonempty selection and compare it with a requirement to use the entire list. The answer continues with independence from another offering and a priestly share. An accompanying libation offering fails the independence requirement even if both other conditions are granted. -/
namespace Talmud.RequirementsForBringingNear
open Catalog

def paragraph1 : List String := ["מנחת", "חובה", "ונאמר", "הכא", "מנחת", "נדבה", "מה", "מנחת", "נדבה", "טעונה", "הגשה", "אף", "מנחת", "חובה", "טעונה", "הגשה"]
def paragraph2 : List String := ["מה", "למנחת", "נדבה", "שכן", "טעונה", "שמן", "ולבונה", "מנחת", "סוטה", "תוכיח"]
def paragraph3 : List String := ["מה", "למנחת", "סוטה", "שכן", "טעונה", "תנופה", "מנחת", "נדבה", "תוכיח"]
def paragraph5 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "הוכשרו", "לבא", "בעשיר", "כבעני", "תאמר", "במנחת", "חוטא", "שלא", "הוכשרה", "לבא", "בעשיר", "כבעני", "תלמוד", "לומר", "את", "המנחה"]
def paragraph13 : List String := ["מה", "למנחת", "חוטא", "שכן", "באה", "חיטין", "מנחת", "סוטה", "תוכיח", "מה", "למנחת", "סוטה", "שכן", "באה", "לברר", "עון", "דמזכרת", "עון", "היא", "מנחת", "חוטא", "תוכיח"]
def paragraph14 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שכן", "שוו", "לקמיצה", "ושוו", "להגשה", "אף", "אני", "אביא", "מנחת", "העומר", "ששוותה", "להן", "לקמיצה", "תשוה", "להן", "להגשה"]
def paragraph17 : List String := ["או", "אינו", "אומר", "והבאת", "אלא", "שיחיד", "מתנדב", "ומביא", "מנחה", "אחרת", "חוץ", "מאלה", "שבענין"]
def paragraph18 : List String := ["ודין", "הוא", "ציבור", "מביא", "מנחה", "מן", "החיטין", "חובה", "ומביא", "מנחה", "מן", "השעורים", "חובה", "אף", "יחיד", "שמביא", "מנחה", "מן", "החיטין", "נדבה", "(יכול)", "יביא", "מנחה", "מן", "השעורין", "נדבה", "תלמוד", "לומר", "אלה", "אין", "לי", "אלא", "אלה"]
def paragraph19 : List String := ["או", "אינו", "אומר", "אלה", "אלא", "לאומר", "הרי", "עלי", "מנחה", "שמביא", "חמישתן", "תלמוד", "לומר", "מאלה", "רצה", "אחת", "מביא", "רצה", "חמישתן", "מביא"]
def paragraph22 : List String := ["והלא", "מנחת", "נסכים", "כולה", "לאישים", "יכול", "יהא", "טעונה", "הגשה", "תלמוד", "לומר", "והקריבה"]
def paragraph23 : List String := ["והא", "אפיקתיה", "והקריב", "והקריבה", "ומה", "ראית", "לרבות", "שאר", "מנחות", "ולהוציא", "מנחת", "נסכים"]
def context60bp15 : List String := ["ומאי", "פרכת", "רבי", "שמעון", "פריך", "הכי", "מה", "להצד", "השוה", "שבהן", "שכן", "מצויין"]
def context60bp16 : List String := ["ורבי", "יהודה", "אדרבה", "הא", "מצוייה", "טפי", "הנך", "זימנין", "דלא", "משכחת", "לה", "כלל"]
def context60bp4 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "ששוו", "לקמיצה", "ושוו", "להגשה", "אף", "אני", "אביא", "מנחת", "חוטא", "ששוה", "להן", "לקמיצה", "תשוה", "להן", "להגשה"]
def context61ap1 : List String := ["מרבה", "אני", "שאר", "מנחות", "שבאות", "בגלל", "עצמן", "ומוציא", "אני", "מנחת", "נסכים", "שאינה", "באה", "בגלל", "עצמה", "והלא", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "באות", "בגלל", "עצמן", "יכול", "יהו", "טעונות", "הגשה"]
def context61ap3 : List String := ["ומה", "ראית", "לרבות", "שאר", "מנחות", "ולהוציא", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "מרבה", "אני", "שאר", "מנחות", "שיש", "מהן", "לאישים", "ובאות", "בגלל", "עצמן", "ויש", "מהן", "לכהנים", "ומוציא", "אני", "שתי", "הלחם", "ולחם", "הפנים", "שאין", "מהן", "לאישים", "ומנחת", "נסכים", "שאינה", "באה", "בגלל", "עצמה", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "שאין", "מהן", "לכהנים"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph5 ++ paragraph13 ++ paragraph14 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph22 ++ paragraph23

def common (caseA caseB : Bool) := caseA && caseB
def brought (altar own priest : Bool) := altar && own && priest
def eligible (offered : Nat) := 1 ≤ offered ∧ offered ≤ 5

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context60bp15.drop 2).take 3 = ["רבי", "שמעון", "פריך"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context60bp16.drop 0).take 3 = ["ורבי", "יהודה", "אדרבה"]) else
  false

theorem twoSources (b : Bool) :
    ((context60bp4.drop 15).take 4 = ["ששוו", "לקמיצה", "ושוו", "להגשה"] ∧
     (words.drop 6).take 10 = ["מה", "מנחת", "נדבה", "טעונה", "הגשה", "אף", "מנחת", "חובה", "טעונה", "הגשה"] ∧
     (words.drop 19).take 7 = ["שכן", "טעונה", "שמן", "ולבונה", "מנחת", "סוטה", "תוכיח"] ∧
     (words.drop 29).take 6 = ["שכן", "טעונה", "תנופה", "מנחת", "נדבה", "תוכיח"]) ∧
    (common true false = false ∧ common false true = false ∧ common true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem sharedObjection (c : Bool) :
    ((context60bp4.drop 15).take 4 = ["ששוו", "לקמיצה", "ושוו", "להגשה"] ∧
     (words.drop 39).take 5 = ["שכן", "הוכשרו", "לבא", "בעשיר", "כבעני"] ∧
     (words.drop 52).take 4 = ["תלמוד", "לומר", "את", "המנחה"]) ∧
    (common true true ≠ common true c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem omer (frequent : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 59).take 6 = ["שכן", "באה", "חיטין", "מנחת", "סוטה", "תוכיח"] ∧
     (words.drop 98).take 11 = ["אף", "אני", "אביא", "מנחת", "העומר", "ששוותה", "להן", "לקמיצה", "תשוה", "להן", "להגשה"]) ∧
    (common true frequent ≠ true ↔ frequent = false) := by
  refine ⟨by decide, ?_⟩
  cases frequent <;> decide

theorem choice (n : Nat) :
    ((words.drop 114).take 5 = ["שיחיד", "מתנדב", "ומביא", "מנחה", "אחרת"] ∧
     (words.drop 148).take 7 = ["תלמוד", "לומר", "אלה", "אין", "לי", "אלא", "אלה"] ∧
     (words.drop 169).take 6 = ["רצה", "אחת", "מביא", "רצה", "חמישתן", "מביא"]) ∧
    (eligible n ∧ n ≠ 5 ↔ 1 ≤ n ∧ n ≤ 4) := by
  refine ⟨by decide, ?_⟩
  unfold eligible
  omega

theorem libations (a p i : Bool) :
    ((context61ap1.drop 7).take 8 = ["ומוציא", "אני", "מנחת", "נסכים", "שאינה", "באה", "בגלל", "עצמה"] ∧
     (context61ap3.drop 15).take 9 = ["שיש", "מהן", "לאישים", "ובאות", "בגלל", "עצמן", "ויש", "מהן", "לכהנים"] ∧
     (words.drop 176).take 4 = ["מנחת", "נסכים", "כולה", "לאישים"] ∧
     (words.drop 191).take 8 = ["ומה", "ראית", "לרבות", "שאר", "מנחות", "ולהוציא", "מנחת", "נסכים"]) ∧
    (brought a false p = false ∧ (brought true i true = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> cases i <;> decide

end Talmud.RequirementsForBringingNear
