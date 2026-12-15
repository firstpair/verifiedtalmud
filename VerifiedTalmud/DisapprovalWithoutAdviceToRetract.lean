import VerifiedTalmud.Catalog
/-! 53a:4. The first coordinate concerns approval of the original commitment, independently of what should now be done. The final clarification supplies a counterexample to that inference. -/
namespace Talmud.DisapprovalWithoutAdviceToRetract
open Catalog

def words : List String := ["אמר", "ליה", "אי", "מינאי", "דידי", "אפי'", "האי", "נמי", "דכתבת", "לא", "ניחא", "לי", "א\"ל", "השתא", "נמי", "אהדר", "בי", "א\"ל", "שוייה", "נפשך", "הדרנא", "לא", "קאמינא"]

abbrev reply59 (approves urgesRetraction : Bool) := approves = false ∧ urgesRetraction = false

theorem textualCase (a r : Bool) :
    ((words.drop 2).take 10 = ["אי", "מינאי", "דידי", "אפי'", "האי", "נמי", "דכתבת", "לא", "ניחא", "לי"]) ∧
    (reply59 a r → a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence  :
    ((words.drop 13).take 4 = ["השתא", "נמי", "אהדר", "בי"] ∧
     (words.drop 18).take 5 = ["שוייה", "נפשך", "הדרנא", "לא", "קאמינא"]) ∧
    (reply59 false false ∧ ¬ reply59 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisapprovalWithoutAdviceToRetract
