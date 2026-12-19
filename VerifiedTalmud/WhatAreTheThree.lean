import VerifiedTalmud.Catalog
/-! 101b:5. Burned. Asked. -/
namespace Talmud.WhatAreTheThree
open Catalog

def words : List String := ["אמר", "מר", "היו", "לשלשתן", "שישרפו", "מאי", "שלשתן"]

abbrev three4759 : Nat := 3

theorem textualCase  :
    ((words.drop 2).take 3 = ["היו", "לשלשתן", "שישרפו"]) ∧
    (three4759 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["מאי", "שלשתן"]) ∧
    (three4759 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatAreTheThree
