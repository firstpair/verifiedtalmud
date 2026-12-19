import VerifiedTalmud.Catalog
/-! 70a:1. Fox grapes. Water. -/
namespace Talmud.FoxGrapesInWater
open Catalog

def words : List String := ["ענבי", "תאלא", "במים"]

abbrev remedy3601 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ענבי", "תאלא"]) ∧
    (remedy3601 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["במים"]) ∧
    (remedy3601 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoxGrapesInWater
