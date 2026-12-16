import VerifiedTalmud.Catalog
/-! 40a:12. The ordinary fish criteria are fins and scales, whereas the proposed comparison mentions egg signs. The correction narrows the comparison to roe. It does not itself settle the question about expert inspection. -/
namespace Talmud.EggSignsApplyToRoe
open Catalog

def words : List String := ["למה", "לי", "מומחה", "לבדוק", "בסימנין", "דתניא", "כסימני", "ביצים", "כך", "סימני", "דגים", "סימני", "דגים", "סלקא", "דעתך", "סימני", "דגים", "סנפיר", "וקשקשת", "כתיב", "בהו", "אלא", "כסימני", "ביצים", "כך", "סימני", "עוברי", "דגים"]

abbrev standard524 (roe : Bool) := if roe then ["egg signs"] else ["fins","scales"]

theorem textualCase  :
    ((words.drop 6).take 5 = ["כסימני", "ביצים", "כך", "סימני", "דגים"] ∧
     (words.drop 15).take 6 = ["סימני", "דגים", "סנפיר", "וקשקשת", "כתיב", "בהו"]) ∧
    (standard524 false = ["fins","scales"] ∧ standard524 false ≠ ["egg signs"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 21).take 7 = ["אלא", "כסימני", "ביצים", "כך", "סימני", "עוברי", "דגים"]) ∧
    (standard524 r = ["egg signs"] ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EggSignsApplyToRoe
