import VerifiedTalmud.Catalog
/-! 108b:1. Asked. Milk of carcass. -/
namespace Talmud.CarcassMilkPermitted
open Catalog

def words : List String := ["חלב", "אמאי", "מותר", "חלב", "נבלה", "הוא"]

abbrev asked5257 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["חלב", "אמאי", "מותר"]) ∧
    (asked5257 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["חלב", "נבלה", "הוא"]) ∧
    (asked5257 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassMilkPermitted
