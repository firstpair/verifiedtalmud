import VerifiedTalmud.Catalog
/-! 37a:14. Model the two stated grounds for protection from cancellation. Either ground suffices independently. A rationale covering only court custody leaves a gap precisely for collateral without transfer of the notes. This is the question posed here. -/
namespace Talmud.TwoDebtsOutsideRemission
open Catalog

def words : List String := ["תנן", "התם", "המלוה", "את", "חבירו", "מעות", "על", "המשכון", "והמוסר", "שטרותיו", "לבית", "דין", "אין", "משמטין", "בשלמא", "מוסר", "שטרותיו", "לב\"ד", "דתפסי", "להו", "בי", "דינא", "אלא", "מלוה", "על", "המשכון", "מאי", "טעמא"]

abbrev retained170 (pledge court : Bool) := pledge || court

theorem textualCase (c : Bool) :
    ((words.drop 2).take 12 = ["המלוה", "את", "חבירו", "מעות", "על", "המשכון", "והמוסר", "שטרותיו", "לבית", "דין", "אין", "משמטין"]) ∧
    (retained170 true c = true ∧ retained170 c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p c : Bool) :
    ((words.drop 14).take 8 = ["בשלמא", "מוסר", "שטרותיו", "לב\"ד", "דתפסי", "להו", "בי", "דינא"] ∧
     (words.drop 22).take 6 = ["אלא", "מלוה", "על", "המשכון", "מאי", "טעמא"]) ∧
    (retained170 p c ≠ c ↔ p = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.TwoDebtsOutsideRemission
