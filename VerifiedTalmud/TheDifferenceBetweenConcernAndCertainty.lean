import VerifiedTalmud.Catalog
/-! 42a:1. The flags indicate which alternatives are possible after the earlier discharge. The objection tests a proposed weakening of Rava’s words. Once some residue is possible, Rava’s stronger wording also requires excluding complete evacuation. -/
namespace Talmud.TheDifferenceBetweenConcernAndCertainty
open Catalog

def words : List String := ["וכי", "תימא", "דילמא", "אשתייר", "אי", "הכי", "חיישינן", "שמא", "נשתייר", "מבעי", "ליה"]

abbrev possible759 (someLeft _allGone : Bool) := someLeft
abbrev certain759 (someLeft allGone : Bool) := someLeft && !allGone

theorem textualCase (s g : Bool) :
    ((words.drop 0).take 4 = ["וכי", "תימא", "דילמא", "אשתייר"]) ∧
    ((possible759 s g = true ∧ certain759 s g = false) ↔ s = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 4).take 7 = ["אי", "הכי", "חיישינן", "שמא", "נשתייר", "מבעי", "ליה"]) ∧
    (certain759 true g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheDifferenceBetweenConcernAndCertainty
