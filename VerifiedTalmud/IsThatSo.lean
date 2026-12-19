import VerifiedTalmud.Catalog
/-! 19a:21. Asked. Asked. -/
namespace Talmud.IsThatSo
open Catalog

def words : List String := ["איני"]

abbrev asked5136 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איני"]) ∧
    (asked5136 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["איני"]) ∧
    (asked5136 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsThatSo
