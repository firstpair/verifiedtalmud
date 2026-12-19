import VerifiedTalmud.Catalog
/-! 86b:1. Yes. His soul departs. -/
namespace Talmud.StruckUntilHeComplies
open Catalog

def words : List String := ["מכין", "אותו", "עד", "שתצא", "נפשו:"]

abbrev struck4345 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מכין", "אותו"]) ∧
    (struck4345 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["עד", "שתצא", "נפשו:"]) ∧
    (struck4345 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StruckUntilHeComplies
