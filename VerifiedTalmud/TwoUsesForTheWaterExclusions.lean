import VerifiedTalmud.Catalog
/-! 84a:15. The proposed objection allocates two distinct expressions within a single subject. Number them by order in the proposal. Flowing and collected liquids exhaust the two slots. This is a challenge to the inference of a separate exclusion for blood. -/
namespace Talmud.TwoUsesForTheWaterExclusions
open Catalog

def words : List String := ["אימא", "אידי", "ואידי", "למעוטי", "שאר", "משקין", "חד", "למעוטי", "זוחלין", "וחד", "למעוטי", "מכונסין"]

abbrev assigned117 (flowing : Bool) := if flowing then 1 else 2

theorem textualCase  :
    ((words.drop 0).take 6 = ["אימא", "אידי", "ואידי", "למעוטי", "שאר", "משקין"]) ∧
    (assigned117 true = 1 ∧ assigned117 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 6).take 6 = ["חד", "למעוטי", "זוחלין", "וחד", "למעוטי", "מכונסין"]) ∧
    (assigned117 f ≠ assigned117 (!f) ∧ (assigned117 f + assigned117 (!f)) = 3) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoUsesForTheWaterExclusions
