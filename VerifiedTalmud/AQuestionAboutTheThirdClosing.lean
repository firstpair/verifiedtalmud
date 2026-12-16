import VerifiedTalmud.Catalog
/-! 49a:13. The question reopens the conclusion of the third blessing. Model the alternatives of redemption of Israel and building Jerusalem by two flags for explicit mentions. Both individual endings meet the formal constraint. The following speakers must address which ending suits the opening. -/
namespace Talmud.AQuestionAboutTheThirdClosing
open Catalog

def words : List String := ["מאי", "הוי", "עלה"]

abbrev closing571 (israel jerusalem : Bool) := decide (israel ≠ jerusalem)

theorem textualCase (i j : Bool) :
    ((words.drop 0).take 3 = ["מאי", "הוי", "עלה"]) ∧
    (closing571 i j = true ↔ (i = true ∧ j = false) ∨ (i = false ∧ j = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases j <;> decide

theorem consequence  :
    ((words.drop 0).take 3 = ["מאי", "הוי", "עלה"]) ∧
    (closing571 true false = true ∧ closing571 false true = true ∧ closing571 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AQuestionAboutTheThirdClosing
