import VerifiedTalmud.Catalog
/-! 28a:1. Restrict the comparison to the two proposed readings. The bird is paired with moth removal and the wild animal with dye. Both alternatives fit a need for blood. A conclusion requiring the bird reading therefore has an explicit counterexample. -/
namespace Talmud.AlternativeUsesInTheBirdProof
open Catalog

def words : List String := ["מאי", "לאו", "בעוף", "דקא", "בעי", "ליה", "לדמיה", "ליניכא", "לא", "בחיה", "דקא", "בעי", "ליה", "לדמיה", "ללכא:"]

abbrev reading162 (bird moth : Bool) := (bird && moth) || (!bird && !moth)

theorem textualCase (b m : Bool) :
    ((words.drop 0).take 8 = ["מאי", "לאו", "בעוף", "דקא", "בעי", "ליה", "לדמיה", "ליניכא"] ∧
     (words.drop 8).take 7 = ["לא", "בחיה", "דקא", "בעי", "ליה", "לדמיה", "ללכא:"]) ∧
    (reading162 b m = true ↔ b = m) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem consequence  :
    ((words.drop 8).take 7 = ["לא", "בחיה", "דקא", "בעי", "ליה", "לדמיה", "ללכא:"]) ∧
    (reading162 true true = true ∧ reading162 false false = true ∧ ¬ (∀ b m, reading162 b m = true → b = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl, fun h => Bool.false_ne_true (h false false rfl)⟩

end Talmud.AlternativeUsesInTheBirdProof
