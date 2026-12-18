import VerifiedTalmud.Catalog
/-! 25a:10–11. In the listed cases the reply treats ordinary presumed agreement as sufficient grounds for court action even on the discretionary reading. Assume the two stated grounds exhaust the explanations. The inference to a mandatory rule requires excluding the alternative presumption. -/
namespace Talmud.PresumedConsentToTheCourtWarning
open Catalog

def paragraph10 : List String := ["איבעיא", "להו", "עוברת", "על", "דת", "ורצה", "בעל", "לקיימה", "מקיימה", "או", "אינו", "מקיימה", "מי", "אמרינן", "בקפידא", "דבעל", "תלא", "רחמנא", "והא", "לא", "קפיד", "או", "דלמא", "כיון", "דקפיד", "קפיד"]
def paragraph11 : List String := ["ת\"ש", "ואלו", "שבית", "דין", "מקנין", "להן", "מי", "שנתחרש", "בעלה", "או", "נשתטה", "או", "שהיה", "חבוש", "בבית", "האסורין", "ואי", "אמרת", "רצה", "בעל", "לקיימה", "מקיימה", "עבדי", "ב\"ד", "מידי", "דדלמא", "לא", "ניחא", "ליה", "לבעל", "סתמא", "דמילתא", "כיון", "דעוברת", "על", "דת", "היא", "מינח", "ניחא", "ליה"]

def words : List String := paragraph10 ++ paragraph11
abbrev warrant1941 (mandatory presumed : Bool) := mandatory || presumed

theorem textualCase (p : Bool) :
    ((words.drop 14).take 4 = ["בקפידא", "דבעל", "תלא", "רחמנא"] ∧
     (words.drop 56).take 10 = ["סתמא", "דמילתא", "כיון", "דעוברת", "על", "דת", "היא", "מינח", "ניחא", "ליה"]) ∧
    (warrant1941 true p = warrant1941 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 18).take 3 = ["והא", "לא", "קפיד"] ∧
     (words.drop 48).take 8 = ["עבדי", "ב\"ד", "מידי", "דדלמא", "לא", "ניחא", "ליה", "לבעל"]) ∧
    ((∀ m, warrant1941 m p = true → m = true) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PresumedConsentToTheCourtWarning
