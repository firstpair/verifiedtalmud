import VerifiedTalmud.Catalog
/-! 140b:1. The flag says whether the comparison is made. “Bird” to exclude non-kosher. -/
namespace Talmud.WhyBirdExcludesUnclean
open Catalog

def words : List String := ["אם", "כן", "צפור", "למעוטי", "עוף", "טמא", "ל\"ל"]

abbrev needed2877 (comparedToYoung : Bool) : Bool := !comparedToYoung

theorem textualCase  :
    ((words.drop 0).take 2 = ["אם", "כן"]) ∧
    (needed2877 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["צפור", "למעוטי", "עוף", "טמא", "ל\"ל"]) ∧
    (needed2877 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyBirdExcludesUnclean
