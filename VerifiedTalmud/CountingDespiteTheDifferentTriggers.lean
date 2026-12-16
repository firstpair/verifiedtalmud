import VerifiedTalmud.Catalog
/-! 37b:1. Hold other conditions fixed and vary only whether the discharge was involuntary. The proposed restriction ties counting during leprosy to exemption for an involuntary discharge. It would deny the zava the permission the extra teaching supplies. -/
namespace Talmud.CountingDespiteTheDifferentTriggers
open Catalog

def words : List String := ["בזב", "משום", "דלא", "מטמא", "באונס", "אבל", "זבה", "דמטמיא", "באונס", "אימא", "לא", "צריכא"]

abbrev trigger191 (female forced : Bool) := female || !forced
abbrev conjecture191 (female : Bool) := !trigger191 female true

theorem textualCase (f : Bool) :
    ((words.drop 0).take 9 = ["בזב", "משום", "דלא", "מטמא", "באונס", "אבל", "זבה", "דמטמיא", "באונס"]) ∧
    (trigger191 true f ≠ trigger191 false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 9).take 3 = ["אימא", "לא", "צריכא"]) ∧
    (conjecture191 false = true ∧ conjecture191 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingDespiteTheDifferentTriggers
