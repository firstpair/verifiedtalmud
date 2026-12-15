import VerifiedTalmud.Catalog
/-! 48b:16. Use the aligned explanation of the terse instruction to exchange the positions on planting under the tree. Both assignments keep one permission and one prohibition. Only the speakers change. -/
namespace Talmud.SwappingTheRainySeasonAttributions
open Catalog

def words : List String := ["אלא", "דרבנן", "אדרבנן", "קשיא", "איפוך"]

inductive Voice where | rabbis | yosei deriving DecidableEq
abbrev permits (swapped : Bool) (v : Voice) := if swapped then v == .yosei else v == .rabbis

theorem textualCase (v : Voice) :
    ((words.drop 0).take 5 = ["אלא", "דרבנן", "אדרבנן", "קשיא", "איפוך"]) ∧
    (permits true v = true ↔ v = .yosei) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    ((words.drop 1).take 4 = ["דרבנן", "אדרבנן", "קשיא", "איפוך"]) ∧
    (permits s .rabbis ≠ permits s .yosei) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SwappingTheRainySeasonAttributions
