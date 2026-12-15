import VerifiedTalmud.Catalog
/-! 93a:1. Separate ownership from the exclusion for a gentile’s offering. Hold other qualifications for laying hands fixed. Apply the ownership test independently to each of two people. No exclusive title is needed. -/
namespace Talmud.AllOwnersAndTheThreeUsesOfHisOffering
open Catalog

def words : List String := ["קראי", "למה", "לי", "קרבנו", "ולא", "קרבן", "חבירו", "קרבנו", "ולא", "קרבן", "עובד", "כוכבים", "קרבנו", "לרבות", "כל", "בעלי", "קרבן", "לסמיכה:"]

abbrev included (owner excludedOffering : Bool) := owner && !excludedOffering

theorem textualCase (g : Bool) :
    ((words.drop 3).take 9 = ["קרבנו", "ולא", "קרבן", "חבירו", "קרבנו", "ולא", "קרבן", "עובד", "כוכבים"]) ∧
    (included false g = false ∧ included g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 12).take 6 = ["קרבנו", "לרבות", "כל", "בעלי", "קרבן", "לסמיכה:"]) ∧
    ((included a false = true ∧ included b false = true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AllOwnersAndTheThreeUsesOfHisOffering
