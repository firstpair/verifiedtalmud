import VerifiedTalmud.Catalog
/-! 51a:1–2. The first flag marks a drop of blood on it, the second a scab; either shows it came before slaughter. That the wound is at least three days older than the slaughter; without one, the claimant must prove his claim. -/
namespace Talmud.BloodDropAndScabbedWound
open Catalog

def paragraph1 : List String := ["בידוע", "שלפני", "שחיטה", "לא", "נמצא", "עליה", "קורט", "דם", "בידוע", "שלאחר", "שחיטה"]
def paragraph2 : List String := ["הגליד", "פי", "המכה", "בידוע", "ששלשה", "ימים", "קודם", "שחיטה", "לא", "הגליד", "פי", "המכה", "המוציא", "מחבירו", "עליו", "הראיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev perforatedBefore (bloodDrop scab : Bool) : Bool := bloodDrop || scab
abbrev daysBefore (scab : Bool) : Nat := if scab then 3 else 0

theorem textualCase  :
    ((words.drop 0).take 3 = ["בידוע", "שלפני", "שחיטה"]) ∧
    (perforatedBefore true false = true ∧ perforatedBefore false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["הגליד", "פי", "המכה", "בידוע", "ששלשה", "ימים", "קודם", "שחיטה"]) ∧
    (daysBefore true = 3 ∧ perforatedBefore false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodDropAndScabbedWound
