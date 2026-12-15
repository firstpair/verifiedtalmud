import VerifiedTalmud.Catalog
/-! 50b:1. The flag records inclusion in the original groups’ earlier zimmun. Other requirements are held fixed. Compare only the condition on the original groups in this paragraph. -/
namespace Talmud.PriorZimmunInTheOriginalGroups
open Catalog

def words : List String := ["ולא", "אמרן", "אלא", "דלא", "אקדימו", "הנך", "ואזמון", "עלייהו", "בדוכתייהו", "אבל", "אזמון", "עלייהו", "בדוכתייהו", "פרח", "זימון", "מינייהו"]

abbrev remaining78 (used : Bool) := !used

theorem textualCase (u : Bool) :
    ((words.drop 9).take 7 = ["אבל", "אזמון", "עלייהו", "בדוכתייהו", "פרח", "זימון", "מינייהו"]) ∧
    (remaining78 u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 3).take 6 = ["דלא", "אקדימו", "הנך", "ואזמון", "עלייהו", "בדוכתייהו"] ∧
     (words.drop 13).take 3 = ["פרח", "זימון", "מינייהו"]) ∧
    (remaining78 a = remaining78 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PriorZimmunInTheOriginalGroups
