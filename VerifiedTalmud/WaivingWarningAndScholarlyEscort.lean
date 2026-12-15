import VerifiedTalmud.Catalog
/-! 25a:12–15. Presumed agreement fixes the choice against withdrawal. Vary the legal power without deciding the dilemma. Model only the advice to waive, assuming it is followed when the husband is willing. -/
namespace Talmud.WaivingWarningAndScholarlyEscort
open Catalog

def paragraph12 : List String := ["איבעיא", "להו", "בעל", "שמחל", "על", "קינויו", "קינויו", "מחול", "או", "אינו", "מחול", "מי", "אמרינן", "בקינוי", "דבעל", "תלא", "רחמנא", "ובעל", "הא", "מחיל", "ליה", "לקינויו", "או", "דלמא", "כיון", "דקני", "ליה", "מעיקרא", "לא", "מצי", "מחיל", "ליה"]
def paragraph13 : List String := ["ת\"ש", "ואלו", "שב\"ד", "מקנין", "להן", "מי", "שנתחרש", "בעלה", "או", "נשתטה", "או", "שהיה", "חבוש", "בבית", "האסורין", "ואי", "אמרת", "בעל", "שמחל", "על", "קינויו", "קינויו", "מחול", "עבדינן", "מידי", "דאתי", "בעל", "מחיל", "ליה", "סתמא", "דמלתא", "אדם", "מסכים", "על", "דעת", "ב\"ד"]
def paragraph14 : List String := ["ת\"ש", "ומוסרין", "לו", "שני", "ת\"ח", "שמא", "יבא", "עליה", "בדרך", "ואי", "אמרת", "בעל", "שמחל", "על", "קינויו", "קינויו", "מחול", "לחליה", "לקינויה", "ולבעול"]
def paragraph15 : List String := ["מ\"ש", "תלמידי", "חכמים", "דגמירי", "דאי", "בעי", "למיבעל", "אמרי", "ליה", "אחליה", "לקינוייך", "ובעלה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev undone (canWaive chooses : Bool) := canWaive && chooses
abbrev adviceWorks (canWaive instructed willing : Bool) := undone canWaive (instructed && willing)

theorem textualCase (w : Bool) :
    ((words.drop 2).take 9 = ["בעל", "שמחל", "על", "קינויו", "קינויו", "מחול", "או", "אינו", "מחול"] ∧
     (words.drop 61).take 7 = ["סתמא", "דמלתא", "אדם", "מסכים", "על", "דעת", "ב\"ד"]) ∧
    (undone w false = false ∧ undone w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w a : Bool) :
    ((words.drop 69).take 4 = ["ומוסרין", "לו", "שני", "ת\"ח"] ∧
     (words.drop 95).take 5 = ["אמרי", "ליה", "אחליה", "לקינוייך", "ובעלה"]) ∧
    (adviceWorks w true a ≠ adviceWorks w false a ↔ w = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.WaivingWarningAndScholarlyEscort
