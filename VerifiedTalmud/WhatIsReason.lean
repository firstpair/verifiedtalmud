import VerifiedTalmud.Catalog
/-! 36a:5. Asked. His. -/
namespace Talmud.WhatIsReason
open Catalog

def words : List String := ["מאי", "טעמיה"]

abbrev asked5684 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מאי"]) ∧
    (asked5684 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["טעמיה"]) ∧
    (asked5684 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsReason
