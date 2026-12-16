import VerifiedTalmud.Catalog
/-! 110b:13. The inclusion expressly reaches a move from a poor dwelling to a pleasant one. For departure from Jerusalem the destination’s quality makes no difference. It attributes the wording of the latter clause to the earlier clause. The same negative occurs twice in that explanation. -/
namespace Talmud.ImprovedHousingOutsideJerusalem
open Catalog

def words : List String := ["ואין", "הכל", "מוציאין", "לאתויי", "מאי", "לאתויי", "אפי'", "מנוה", "הרעה", "לנוה", "היפה", "ואיידי", "דתנא", "רישא", "אין", "מוציאין", "תנא", "סיפא", "נמי", "אין", "מוציאין:"]

abbrev narrow174 (leaving better : Bool) := leaving && !better
abbrev protected174 (leaving better : Bool) := narrow174 leaving better || (leaving && better)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 11 = ["ואין", "הכל", "מוציאין", "לאתויי", "מאי", "לאתויי", "אפי'", "מנוה", "הרעה", "לנוה", "היפה"]) ∧
    (protected174 true b = true ∧ (protected174 true b ≠ narrow174 true b ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 11).take 10 = ["ואיידי", "דתנא", "רישא", "אין", "מוציאין", "תנא", "סיפא", "נמי", "אין", "מוציאין:"]) ∧
    ((words.filter (· == "אין")).length = 2 ∧ words.getLast? = some "מוציאין:") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImprovedHousingOutsideJerusalem
