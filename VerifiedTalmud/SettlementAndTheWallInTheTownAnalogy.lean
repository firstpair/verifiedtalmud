import VerifiedTalmud.Catalog
/-! 26a:3. Simultaneous events are left outside the two strict sequences. The analogy supplies the wall-first premise. -/
namespace Talmud.SettlementAndTheWallInTheTownAnalogy
open Catalog

def words : List String := ["איזו", "היא", "חדשה", "ואיזו", "היא", "ישנה", "חדשה", "שהוקפה", "ולבסוף", "ישבה", "ישנה", "ישבה", "ולבסוף", "הוקפה", "והאי", "נמי", "כהוקפה", "ולבסוף", "ישבה", "דמי"]

abbrev newTown57 (wall settled : Nat) := wall < settled
abbrev oldTown57 (wall settled : Nat) := settled < wall

theorem textualCase (w s : Nat) :
    ((words.drop 6).take 8 = ["חדשה", "שהוקפה", "ולבסוף", "ישבה", "ישנה", "ישבה", "ולבסוף", "הוקפה"]) ∧
    ((newTown57 w s ∨ oldTown57 w s) ↔ w ≠ s) := by
  refine ⟨by decide, ?_⟩
  unfold newTown57 oldTown57
  omega

theorem consequence (w s : Nat) :
    ((words.drop 14).take 6 = ["והאי", "נמי", "כהוקפה", "ולבסוף", "ישבה", "דמי"]) ∧
    (newTown57 w s → ¬ oldTown57 w s) := by
  refine ⟨by decide, ?_⟩
  unfold newTown57 oldTown57
  omega

end Talmud.SettlementAndTheWallInTheTownAnalogy
