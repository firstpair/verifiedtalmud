import VerifiedTalmud.Catalog
/-! 141b:28. Yes. Yes. -/
namespace Talmud.ShabbatIfSoThen
open Catalog

def words : List String := ["אי", "הכי"]

abbrev ifSo5114 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אי"]) ∧
    (ifSo5114 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["הכי"]) ∧
    (ifSo5114 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShabbatIfSoThen
