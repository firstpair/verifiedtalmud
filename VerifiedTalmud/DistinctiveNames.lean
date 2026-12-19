import VerifiedTalmud.Catalog
/-! 11a:1. Yes. Distinctive. -/
namespace Talmud.DistinctiveNames
open Catalog

def words : List String := ["בשמות", "מובהקין"]

abbrev distinctive4052 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בשמות"]) ∧
    (distinctive4052 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["מובהקין"]) ∧
    (distinctive4052 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistinctiveNames
