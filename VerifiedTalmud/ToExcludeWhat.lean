import VerifiedTalmud.Catalog
/-! 18b:7. The flag says whether a number was stated. The Gemara asks. -/
namespace Talmud.ToExcludeWhat
open Catalog

def words : List String := ["למעוטי", "מאי"]

abbrev excludes2765 (three : Bool) : Bool := three

theorem textualCase  :
    ((words.drop 0).take 1 = ["למעוטי"]) ∧
    (excludes2765 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["מאי"]) ∧
    (excludes2765 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToExcludeWhat
