import VerifiedTalmud.Catalog
import VerifiedTalmud.PureOrHeldInAbeyance
/-! 19b:1. Read with 19a, abeyance means neither definite impurity nor definite purity for the disputed colors. The proof uses the two fields of the preceding model. Beit Hillel’s declaration of purity excludes suspension of judgment. -/
namespace Talmud.WhatAbeyanceAdds
open Catalog

def words : List String := ["לתלות"]

abbrev pending124 (v : Bool × Bool) := !v.1 && !v.2
abbrev earlier124 := Talmud.PureOrHeldInAbeyance.verdict114

theorem textualCase  :
    ((words.drop 0).take 1 = ["לתלות"]) ∧
    (pending124 (earlier124 false) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 0).take 1 = ["לתלות"]) ∧
    (pending124 (earlier124 h) = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhatAbeyanceAdds
