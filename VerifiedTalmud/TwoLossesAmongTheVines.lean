import VerifiedTalmud.Catalog
/-! 31a:9. Track damage to land in the grazing comparison. The path is the other location. Fix the vineyard. Compare the grazing threat to land with the animal’s risk of laceration for each gait. -/
namespace Talmud.TwoLossesAmongTheVines
open Catalog

def words : List String := ["כי", "קתני", "רועה", "בדרך", "לא", "הויא", "אבידה", "הא", "רועה", "בין", "הכרמים", "הויא", "אבידה", "באבידת", "קרקע", "וכי", "קתני", "רצה", "בין", "הכרמים", "הויא", "אבידה", "הא", "רועה", "בין", "הכרמים", "לא", "הויא", "אבידה", "באבידת", "גופה", "דרצה", "בין", "הכרמים", "מסקבא", "ורועה", "בין", "הכרמים", "לא", "מסקבא"]

abbrev landRiskWhileGrazing (vineyard : Bool) := vineyard
abbrev animalRiskAmongVines (running : Bool) := running

theorem textualCase  :
    ((words.drop 7).take 8 = ["הא", "רועה", "בין", "הכרמים", "הויא", "אבידה", "באבידת", "קרקע"]) ∧
    (landRiskWhileGrazing true = true ∧ landRiskWhileGrazing false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 29).take 11 = ["באבידת", "גופה", "דרצה", "בין", "הכרמים", "מסקבא", "ורועה", "בין", "הכרמים", "לא", "מסקבא"]) ∧
    (animalRiskAmongVines r ≠ landRiskWhileGrazing true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoLossesAmongTheVines
