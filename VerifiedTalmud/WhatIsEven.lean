import VerifiedTalmud.Catalog
/-! 53b:10. Asked. Asked. -/
namespace Talmud.WhatIsEven
open Catalog

def words : List String := ["גמ׳", "מאי", "אפי'"]

abbrev asked5442 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 1 = ["מאי"]) ∧
    (asked5442 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["אפי'"]) ∧
    (asked5442 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsEven
