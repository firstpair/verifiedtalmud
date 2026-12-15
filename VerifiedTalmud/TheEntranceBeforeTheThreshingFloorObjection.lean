import VerifiedTalmud.Catalog
/-! 24a:18. Use distinct event times for the entrance and enclosure. This tests the premise alone. The answer retains the earlier entrance as evidence of residential use even with a threshing floor. -/
namespace Talmud.TheEntranceBeforeTheThreshingFloorObjection
open Catalog

def words : List String := ["פתח", "ולבסוף", "הוקף", "פשיטא", "לא", "צריכא", "דאית", "ביה", "בי", "דרי", "מהו", "דתימא", "אדעתא", "דבי", "דרי", "עבדיה", "קמ\"ל"]

abbrev prior57 (door fence : Nat) := door < fence
abbrev objection57 (door fence : Nat) (floor : Bool) := prior57 door fence ∧ floor = false

theorem textualCase (d f : Nat) :
    ((words.drop 0).take 4 = ["פתח", "ולבסוף", "הוקף", "פשיטא"]) ∧
    (prior57 d f → ¬ prior57 f d) := by
  refine ⟨by decide, ?_⟩
  unfold prior57
  omega

theorem consequence (d f : Nat) (b : Bool) :
    ((words.drop 6).take 4 = ["דאית", "ביה", "בי", "דרי"] ∧
     (words.drop 10).take 7 = ["מהו", "דתימא", "אדעתא", "דבי", "דרי", "עבדיה", "קמ\"ל"]) ∧
    ((prior57 d f ∧ ¬ objection57 d f b) ↔ d < f ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> simp [objection57, prior57]

end Talmud.TheEntranceBeforeTheThreshingFloorObjection
