import VerifiedTalmud.Catalog
/-! 38a:6. Asked. Second verse. -/
namespace Talmud.WhatAndItSays
open Catalog

def words : List String := ["מאי", "ואומר"]

abbrev asked5139 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מאי"]) ∧
    (asked5139 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["ואומר"]) ∧
    (asked5139 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatAndItSays
