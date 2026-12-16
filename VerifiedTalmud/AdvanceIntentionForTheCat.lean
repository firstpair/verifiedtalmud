import VerifiedTalmud.Catalog
/-! 143a:1. The reply treats predictable spoilage as a reason to infer an earlier intention to feed the cat even without an independently stated plan. Anticipated spoilage changes the result only if there is no other plan to begin with. The test concerns evidence of preparation. -/
namespace Talmud.AdvanceIntentionForTheCat
open Catalog

def words : List String := ["התם", "כיון", "דמסרח", "דעתיה", "עילויה", "מאתמול"]

abbrev prepared478 (expectedSpoilage priorPlan : Bool) := expectedSpoilage || priorPlan

theorem textualCase (p : Bool) :
    ((words.drop 0).take 6 = ["התם", "כיון", "דמסרח", "דעתיה", "עילויה", "מאתמול"]) ∧
    (prepared478 true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 3).take 3 = ["דעתיה", "עילויה", "מאתמול"]) ∧
    (prepared478 true p ≠ prepared478 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AdvanceIntentionForTheCat
