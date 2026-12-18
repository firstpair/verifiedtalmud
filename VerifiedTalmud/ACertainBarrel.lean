import VerifiedTalmud.Catalog
/-! 60a:8. A barrel. A barrel. -/
namespace Talmud.ACertainBarrel
open Catalog

def words : List String := ["ההוא", "חביתא"]

abbrev story3055 : String := "barrel"

theorem textualCase  :
    ((words.drop 0).take 1 = ["ההוא"]) ∧
    (story3055 = "barrel") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["חביתא"]) ∧
    (story3055.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ACertainBarrel
