import VerifiedTalmud.Catalog
/-! 8a:11. Asked. Their view. -/
namespace Talmud.AndTheRabbisWhat
open Catalog

def words : List String := ["ורבנן", "מאי"]

abbrev asked3700 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ורבנן"]) ∧
    (asked3700 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["מאי"]) ∧
    (asked3700 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AndTheRabbisWhat
