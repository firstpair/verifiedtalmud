import VerifiedTalmud.Catalog
/-! 12b:1. The first field denotes exemption from Torah liability and the second permission in advance. The first class is a counterexample. The second class permits the act in advance while sharing the same exemption. -/
namespace Talmud.ExemptionAndAdvancePermission
open Catalog

def words : List String := ["יש", "מהן", "פטור", "אבל", "אסור", "ויש", "מהן", "מותר", "לכתחלה"]

abbrev statuses440 (permitted : Bool) := (true,permitted)

theorem textualCase  :
    ((words.drop 0).take 5 = ["יש", "מהן", "פטור", "אבל", "אסור"]) ∧
    ((statuses440 false).1 = true ∧ (statuses440 false).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["ויש", "מהן", "מותר", "לכתחלה"]) ∧
    ((statuses440 true).1 = (statuses440 false).1 ∧ statuses440 true ≠ statuses440 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptionAndAdvancePermission
