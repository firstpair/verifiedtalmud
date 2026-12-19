import VerifiedTalmud.Catalog
/-! 122b:1. For. For majority. -/
namespace Talmud.LitForTheMajority
open Catalog

def words : List String := ["אדעתא", "דרובא", "מדלקי"]

abbrev majority5519 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אדעתא"]) ∧
    (majority5519 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["דרובא", "מדלקי"]) ∧
    (majority5519 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LitForTheMajority
