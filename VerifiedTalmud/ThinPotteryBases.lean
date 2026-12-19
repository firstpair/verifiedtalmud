import VerifiedTalmud.Catalog
/-! 54b:13. Asked. Unsupported. -/
namespace Talmud.ThinPotteryBases
open Catalog

def words : List String := ["תא", "שמע", "הדקין", "שבכלי", "חרס", "הן", "וקרקרותיהן", "ודופנותיהם", "יושבין", "שלא", "מסומכין"]

abbrev sit4724 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 3 = ["הדקין", "שבכלי", "חרס"]) ∧
    (sit4724 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["יושבין", "שלא", "מסומכין"]) ∧
    (sit4724 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThinPotteryBases
