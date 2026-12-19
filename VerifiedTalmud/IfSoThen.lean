import VerifiedTalmud.Catalog
/-! 67b:17. Yes. Yes. -/
namespace Talmud.IfSoThen
open Catalog

def words : List String := ["אי", "הכי"]

abbrev ifSo4733 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אי"]) ∧
    (ifSo4733 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["הכי"]) ∧
    (ifSo4733 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IfSoThen
