import VerifiedTalmud.Catalog
/-! 4b:7. Asked. The Gemara asks. -/
namespace Talmud.WhatDoTheyDispute
open Catalog

def words : List String := ["במאי", "קא", "מפלגי"]

abbrev asked3595 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["במאי"]) ∧
    (asked3595 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["קא", "מפלגי"]) ∧
    (asked3595 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatDoTheyDispute
