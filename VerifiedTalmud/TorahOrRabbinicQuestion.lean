import VerifiedTalmud.Catalog
/-! 13a:7. This. Torah or rabbinic. -/
namespace Talmud.TorahOrRabbinicQuestion
open Catalog

def words : List String := ["הכי", "קא", "מיבעיא", "ליה", "דאורייתא", "או", "דרבנן"]

abbrev asked5604 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["הכי", "קא", "מיבעיא", "ליה"]) ∧
    (asked5604 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["דאורייתא", "או", "דרבנן"]) ∧
    (asked5604 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahOrRabbinicQuestion
