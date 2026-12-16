import VerifiedTalmud.Catalog
/-! 53a:14. The stated exception covers one claw. The model is restricted to counts one through three. For either count the arrangement must match the row in the paw. -/
namespace Talmud.MoistClawsInARow
open Catalog

def words : List String := ["ולחה", "נמי", "לא", "אמרן", "אלא", "חדא", "אבל", "תרתי", "ותלת", "חיישינן", "והוא", "דקיימא", "בדרא", "דסיחופיה"]

abbrev concern578 (count : Nat) (aligned : Bool) := (count = 2 ∨ count = 3) ∧ aligned = true

theorem textualCase (a : Bool) :
    ((words.drop 0).take 6 = ["ולחה", "נמי", "לא", "אמרן", "אלא", "חדא"]) ∧
    (¬ concern578 1 a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 6).take 8 = ["אבל", "תרתי", "ותלת", "חיישינן", "והוא", "דקיימא", "בדרא", "דסיחופיה"]) ∧
    ((concern578 2 a ∧ concern578 3 a) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MoistClawsInARow
