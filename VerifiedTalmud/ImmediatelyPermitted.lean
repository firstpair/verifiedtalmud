import VerifiedTalmud.Catalog
/-! 4b:1. Immediately. They exchange. -/
namespace Talmud.ImmediatelyPermitted
open Catalog

def words : List String := ["מותר", "מיד", "מפני", "שהן", "מחליפין"]

abbrev immediately4187 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מותר", "מיד"]) ∧
    (immediately4187 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["מפני", "שהן", "מחליפין"]) ∧
    (immediately4187 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmediatelyPermitted
