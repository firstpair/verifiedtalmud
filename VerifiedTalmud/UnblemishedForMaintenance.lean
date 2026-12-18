import VerifiedTalmud.Catalog
/-! 5b:25. Consecrating unblemished for maintenance. Scripture states. -/
namespace Talmud.UnblemishedForMaintenance
open Catalog

def words : List String := ["והרי", "מקדיש", "תמימין", "לבדק", "הבית", "דאמר", "רחמנא"]

abbrev effective3460 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["והרי", "מקדיש", "תמימין", "לבדק", "הבית"]) ∧
    (effective3460 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["דאמר", "רחמנא"]) ∧
    (effective3460 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnblemishedForMaintenance
