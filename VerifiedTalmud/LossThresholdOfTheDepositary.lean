import VerifiedTalmud.Catalog
/-! 38b:3. Treat major and minor damage as independent possible grounds for concern. The broader view also counts small damage. The two assessments converge when major loss already suffices. -/
namespace Talmud.LossThresholdOfTheDepositary
open Catalog

def words : List String := ["במאי", "קא", "מיפלגי", "דמר", "סבר", "להפסד", "מרובה", "חששו", "להפסד", "מועט", "לא", "חששו", "ומר", "סבר", "אפילו", "להפסד", "מועט", "נמי", "חששו:"]

abbrev concerned (includeSmall major minor : Bool) := major || (includeSmall && minor)

theorem textualCase (m s : Bool) :
    ((words.drop 5).take 7 = ["להפסד", "מרובה", "חששו", "להפסד", "מועט", "לא", "חששו"]) ∧
    (concerned false m s = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m s : Bool) :
    ((words.drop 14).take 5 = ["אפילו", "להפסד", "מועט", "נמי", "חששו:"]) ∧
    (concerned true m s ≠ concerned false m s ↔ m = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.LossThresholdOfTheDepositary
