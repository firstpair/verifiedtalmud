import VerifiedTalmud.Catalog
/-! 19a:2–3. Both courtyard cases repeat the same response to departure. A proposed restriction of nonintervention to dependents predicts intervention for the other recipient. The second case excludes it. -/
namespace Talmud.CourtyardFoodAndTheProposedDistinction
open Catalog

def paragraph2 : List String := ["ת\"ר", "נותנין", "מזונות", "לפני", "הכלב", "בחצר", "נטלו", "ויצא", "אין", "נזקקין", "לו"]
def paragraph3 : List String := ["כיוצא", "בו", "נותנין", "מזונות.", "לפני", "הנכרי", "בחצר", "נטלו", "ויצא", "אין", "נזקקין", "לו", "הא", "תו", "למה", "לי", "היינו", "הך", "מהו", "דתימא", "האי", "רמי", "עליה", "והאי", "לא", "רמי", "עליה", "קמ\"ל:"]

def words : List String := paragraph2 ++ paragraph3
abbrev intervene65 (obligation onlyDependents : Bool) := onlyDependents && !obligation

theorem textualCase  :
    ((words.drop 3).take 8 = ["לפני", "הכלב", "בחצר", "נטלו", "ויצא", "אין", "נזקקין", "לו"] ∧
     (words.drop 15).take 8 = ["לפני", "הנכרי", "בחצר", "נטלו", "ויצא", "אין", "נזקקין", "לו"]) ∧
    (words.count "בחצר" = 2 ∧ words.count "ויצא" = 2 ∧ words.count "נזקקין" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (policy : Bool) :
    ((words.drop 31).take 8 = ["האי", "רמי", "עליה", "והאי", "לא", "רמי", "עליה", "קמ\"ל:"]) ∧
    (intervene65 true policy = false ∧ (intervene65 false policy = false ↔ policy = false)) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> decide

end Talmud.CourtyardFoodAndTheProposedDistinction
