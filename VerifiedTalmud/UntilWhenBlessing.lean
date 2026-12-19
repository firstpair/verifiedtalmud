import VerifiedTalmud.Catalog
/-! 53b:20. Asked. The mishna. -/
namespace Talmud.UntilWhenBlessing
open Catalog

def words : List String := ["עד", "אימתי", "הוא", "וכו':"]

abbrev asked3580 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["עד", "אימתי"]) ∧
    (asked3580 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["הוא", "וכו':"]) ∧
    (asked3580 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilWhenBlessing
