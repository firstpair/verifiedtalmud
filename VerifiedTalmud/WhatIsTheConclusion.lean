import VerifiedTalmud.Catalog
/-! 6b:6. Asked. Asked. -/
namespace Talmud.WhatIsTheConclusion
open Catalog

def words : List String := ["מאי", "הוי", "עלה"]

abbrev asked4891 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מאי"]) ∧
    (asked4891 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["הוי", "עלה"]) ∧
    (asked4891 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsTheConclusion
