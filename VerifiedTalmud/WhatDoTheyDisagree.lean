import VerifiedTalmud.Catalog
/-! 30a:9. Asked. Yes. -/
namespace Talmud.WhatDoTheyDisagree
open Catalog

def words : List String := ["במאי", "קא", "מיפלגי"]

abbrev asked5698 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["במאי"]) ∧
    (asked5698 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["קא", "מיפלגי"]) ∧
    (asked5698 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatDoTheyDisagree
