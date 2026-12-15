import VerifiedTalmud.Catalog
/-! 62b:12. The two flags represent a stated difference and the existence of another difference. Two possible inventories yield the same positive comparison. -/
namespace Talmud.BroaderCoverageWithoutExhaustion
open Catalog

def words : List String := ["מי", "קתני", "אין", "בין", "מרובה", "קתני", "תנא", "ושייר:"]

abbrev broader (listed omitted : Bool) := listed || omitted
abbrev observation (omitted : Bool) := broader true omitted

theorem textualCase (other : Bool) :
    ((words.drop 0).take 6 = ["מי", "קתני", "אין", "בין", "מרובה", "קתני"]) ∧
    (observation other = true) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence  :
    ((words.drop 6).take 2 = ["תנא", "ושייר:"]) ∧
    (observation true = observation false ∧ broader false true ≠ broader false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BroaderCoverageWithoutExhaustion
