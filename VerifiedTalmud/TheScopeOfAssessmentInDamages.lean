import VerifiedTalmud.Catalog
/-! 91a:6–7. Model the two alternatives of the question. Fatal labels the agreed comparison class. Leave the dilemma open. Equality refers only to requiring assessment. -/
namespace Talmud.TheScopeOfAssessmentInDamages
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "יש", "אומד", "לנזקין", "או", "אין", "אומד", "לנזקין"]
def paragraph7 : List String := ["מי", "אמרינן", "לקטלא", "הוא", "דאמדינן", "בהכי", "נפקא", "נשמה", "בהכי", "לא", "נפקא", "נשמה", "אבל", "לנזקין", "כל", "דהו", "או", "דלמא", "לא", "שנא"]

def words : List String := paragraph6 ++ paragraph7
abbrev assess (fatal extendRule : Bool) := fatal || extendRule

theorem textualCase (f : Bool) :
    ((words.drop 2).take 7 = ["יש", "אומד", "לנזקין", "או", "אין", "אומד", "לנזקין"] ∧
     (words.drop 11).take 3 = ["לקטלא", "הוא", "דאמדינן"]) ∧
    (assess f true ≠ assess f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    ((words.drop 21).take 8 = ["אבל", "לנזקין", "כל", "דהו", "או", "דלמא", "לא", "שנא"]) ∧
    (assess true e = assess false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheScopeOfAssessmentInDamages
