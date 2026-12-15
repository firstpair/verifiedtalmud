import VerifiedTalmud.Catalog
/-! 80a:9–10. Model the two possible treatments of paternity for this hybrid mother. Potential coverage warrants restraint and definite coverage is necessary for lashes. Compare rejection of partial sheep status here with the hypothetical inclusive reading. -/
namespace Talmud.UncertainPaternityAndDefiniteWarning
open Catalog

def paragraph9 : List String := ["איסורא", "איכא", "דלמא", "אין", "חוששין", "לזרע", "האב", "והאי", "שה", "מעליא", "הוא", "מלקות", "ליכא", "דלמא", "חוששין", "לזרע", "האב"]
def paragraph10 : List String := ["ושה", "ואפילו", "מקצת", "שה", "לא", "אמרינן"]

def words : List String := paragraph9 ++ paragraph10
abbrev covered (considerFather acceptPart : Bool) := !considerFather || acceptPart
abbrev possible (p : Bool) := covered false p || covered true p
abbrev certain (p : Bool) := covered false p && covered true p

theorem textualCase  :
    ((words.drop 0).take 11 = ["איסורא", "איכא", "דלמא", "אין", "חוששין", "לזרע", "האב", "והאי", "שה", "מעליא", "הוא"] ∧
     (words.drop 11).take 6 = ["מלקות", "ליכא", "דלמא", "חוששין", "לזרע", "האב"]) ∧
    (possible false = true ∧ certain false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 17).take 6 = ["ושה", "ואפילו", "מקצת", "שה", "לא", "אמרינן"]) ∧
    (covered false p ≠ covered true p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UncertainPaternityAndDefiniteWarning
