import VerifiedTalmud.Catalog
/-! 46a:1. Rav Hamnuna’s argument begun on 45b assumes two signs and places the threshold strictly after the examination period. The test concerns the status inferred at the time the signs appear. It records the argument rather than settling the dispute. -/
namespace Talmud.DuringThePeriodOrAfterIt
open Catalog

def words : List String := ["וטעמא", "דלאחר", "זמן", "הוא", "דגמר'", "לה", "למילתיה", "הא", "תוך", "זמן", "כלפני", "זמן"]

abbrev after761 (signs : Bool) (t finish : Nat) := signs = true ∧ finish < t

theorem textualCase (f : Nat) :
    ((words.drop 0).take 7 = ["וטעמא", "דלאחר", "זמן", "הוא", "דגמר'", "לה", "למילתיה"]) ∧
    (¬ after761 true f f ∧ after761 true (f + 1) f) := by
  refine ⟨by decide, ?_⟩
  simp [after761] <;> omega

theorem consequence (b start t f : Nat) :
    ((words.drop 7).take 5 = ["הא", "תוך", "זמן", "כלפני", "זמן"]) ∧
    (b < start → start ≤ t → t ≤ f → (after761 true t f ↔ after761 true b f)) := by
  refine ⟨by decide, ?_⟩
  simp [after761] <;> omega

end Talmud.DuringThePeriodOrAfterIt
