import VerifiedTalmud.Catalog
/-! 26b:1. The handful is in the left hand in the case begun on 26a. Either improper intention suffices. Restricting the test to these defects, the left hand fails the service condition for piggul liability even with late consumption intended. -/
namespace Talmud.ImproperIntentWithTheHandfulInTheLeft
open Catalog

def words : List String := ["וחישב", "עליה", "בין", "חוץ", "למקומו", "בין", "חוץ", "לזמנו", "פסול", "ואין", "בו", "כרת"]

abbrev invalid706 (place time : Bool) := place || time
abbrev karet706 (properService time : Bool) := properService && time

theorem textualCase (p t : Bool) :
    ((words.drop 0).take 9 = ["וחישב", "עליה", "בין", "חוץ", "למקומו", "בין", "חוץ", "לזמנו", "פסול"]) ∧
    (invalid706 p t = false ↔ p = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p t : Bool) :
    ((words.drop 9).take 3 = ["ואין", "בו", "כרת"]) ∧
    ((invalid706 p t = true ∧ karet706 false t = false) ↔ p = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.ImproperIntentWithTheHandfulInTheLeft
