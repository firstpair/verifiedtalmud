import VerifiedTalmud.Catalog
/-! 47b:1–2. Hold repentance absent. For an unjust death use the first distinction. For judicial execution use the subsequent reply requiring burial as well. This compares stages of the argument. The reply distinguishes eligibility before burial from the state after burial. The example uses a separate initial grave. -/
namespace Talmud.DeathBurialAndTheTimingOfAtonement
open Catalog

def paragraph1 : List String := ["הרוגי", "מלכות", "להרוגי", "בית", "דין", "הרוגי", "מלכות", "כיון", "דשלא", "בדין", "קא", "מיקטלי", "הויא", "להו", "כפרה", "הרוגי", "בית", "דין", "כיון", "דבדין", "קא", "מיקטלי", "לא", "הוי", "להו", "כפרה"]
def paragraph2 : List String := ["תדע", "דתנן", "לא", "היו", "קוברין", "אותו", "בקברות", "אבותיו", "ואי", "סלקא", "דעתך", "כיון", "דאיקטול", "הויא", "להו", "כפרה", "ליקברו", "מיתה", "וקבורה", "בעינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev timing1407 (unjust died buried : Bool) := died && (unjust || buried)

theorem textualCase (d b : Bool) :
    ((words.drop 5).take 10 = ["הרוגי", "מלכות", "כיון", "דשלא", "בדין", "קא", "מיקטלי", "הויא", "להו", "כפרה"] ∧
     (words.drop 15).take 11 = ["הרוגי", "בית", "דין", "כיון", "דבדין", "קא", "מיקטלי", "לא", "הוי", "להו", "כפרה"]) ∧
    (timing1407 true d b ≠ timing1407 false d b ↔ d = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem consequence  :
    ((words.drop 28).take 6 = ["לא", "היו", "קוברין", "אותו", "בקברות", "אבותיו"] ∧
     (words.drop 43).take 3 = ["מיתה", "וקבורה", "בעינן"]) ∧
    (timing1407 false true false = false ∧ timing1407 false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathBurialAndTheTimingOfAtonement
