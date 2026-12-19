import VerifiedTalmud.Catalog
/-! 23a:1. No. Not jointly. -/
namespace Talmud.NoJointGuiltOffering
open Catalog

def words : List String := ["אין", "שנים", "מביאין", "אשם", "אחד"]

abbrev joint4054 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["אין", "שנים", "מביאין"]) ∧
    (joint4054 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["אשם", "אחד"]) ∧
    (joint4054 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoJointGuiltOffering
