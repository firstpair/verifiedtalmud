import VerifiedTalmud.Catalog
/-! 60b:6–12. Compare the textual assignments for bringing near. Rabbi Shimon has a separate expression for the sota offering. The sinner and omer offerings share the limitation to fine flour. The coarse-flour case undermines this particular analogy. -/
namespace Talmud.TwoUsesOfTheBringingVerb
open Catalog

def paragraph6 : List String := ["רבי", "שמעון", "אומר", "והבאת", "לרבות", "מנחת", "העומר", "להגשה", "וכן", "הוא", "אומר", "(ויקרא", "כג,", "י)", "והבאתם", "את", "עומר", "ראשית", "קצירכם", "אל", "הכהן", "והקריבה", "לרבות", "מנחת", "סוטה", "להגשה", "וכן", "הוא", "אומר", "(במדבר", "ה,", "כה)", "והקריב", "אותה", "אל", "המזבח"]
def paragraph7 : List String := ["ודין", "הוא", "ומה", "מנחת", "חוטא", "שאינה", "טעונה", "תנופה", "טעונה", "הגשה", "מנחת", "סוטה", "שטעונה", "תנופה", "אינו", "דין", "שטעונה", "הגשה", "מה", "למנחת", "חוטא", "שכן", "באה", "חיטין"]
def paragraph8 : List String := ["מנחת", "העומר", "תוכיח", "מה", "למנחת", "העומר", "שכן", "טעונה", "שמן", "ולבונה", "מנחת", "חוטא", "תוכיח"]
def paragraph9 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "ששוו", "לקמיצה", "ושוו", "להגשה", "אף", "אני", "אביא", "מנחת", "סוטה", "ששוותה", "להן", "לקמיצה", "תשוה", "להן", "להגשה"]
def paragraph10 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הוכשרו", "לבא", "קמח", "תאמר", "מנחת", "סוטה", "שהוכשרה", "לבא", "קמח", "תלמוד", "לומר", "והקריבה"]
def paragraph11 : List String := ["ר'", "יהודה", "אומר", "והבאת", "לרבות", "מנחת", "סוטה", "להגשה", "וכן", "הוא", "אומר", "(במדבר", "ה,", "טו)", "והביא", "את", "קרבנה", "עליה"]
def paragraph12 : List String := ["אבל", "מנחת", "העומר", "לא", "צריכא", "קרא", "מאי", "טעמא", "מדינא", "קא", "אתיא", "ומה", "מנחת", "חוטא", "שאינה", "טעונה", "תנופה", "טעונה", "הגשה", "מנחת", "העומר", "שטעונה", "תנופה", "אינו", "דין", "שטעונה", "הגשה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
inductive Offering where | omer | sota | sinner deriving DecidableEq
open Offering
abbrev verb (p : Person) := if p = «shimon-bar-yochai» then omer else sota
abbrev fineOnly (x : Offering) := x ≠ sota

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 121).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["והבאת", "לרבות", "מנחת", "העומר", "להגשה"] ∧
     (words.drop 21).take 5 = ["והקריבה", "לרבות", "מנחת", "סוטה", "להגשה"] ∧
     (words.drop 124).take 5 = ["והבאת", "לרבות", "מנחת", "סוטה", "להגשה"]) ∧
    (verb «shimon-bar-yochai» = omer ∧ verb «rabbi-yehudah-b-ilai» = sota ∧ verb «shimon-bar-yochai» ≠ verb «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 85).take 7 = ["הצד", "השוה", "שבהן", "ששוו", "לקמיצה", "ושוו", "להגשה"] ∧
     (words.drop 107).take 11 = ["שכן", "לא", "הוכשרו", "לבא", "קמח", "תאמר", "מנחת", "סוטה", "שהוכשרה", "לבא", "קמח"]) ∧
    (fineOnly sinner ∧ fineOnly omer ∧ ¬ fineOnly sota) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoUsesOfTheBringingVerb
