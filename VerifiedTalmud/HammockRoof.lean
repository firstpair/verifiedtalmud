import VerifiedTalmud.Catalog
/-! 25b:1. The flag says whether the roof is level. A hammock-like roof. -/
namespace Talmud.HammockRoof
open Catalog

def words : List String := ["אי", "דעבידא", "כי", "אכסדרה", "הכי", "נמי", "הב\"ע", "דעבדה", "כי", "אורזילא"]

abbrev descends3081 (level : Bool) : Bool := level

theorem textualCase  :
    ((words.drop 0).take 6 = ["אי", "דעבידא", "כי", "אכסדרה", "הכי", "נמי"]) ∧
    (descends3081 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["הב\"ע", "דעבדה", "כי", "אורזילא"]) ∧
    (descends3081 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HammockRoof
