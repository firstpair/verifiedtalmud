import VerifiedTalmud.Catalog
/-! 9a:1. The flag says whether one ten-thousandth was reserved. One ten-thousandth reserved. -/
namespace Talmud.ExceptOneTenThousandth
open Catalog

def words : List String := ["לעולם", "הוא", "בן", "חורין", "עד", "שיאמר", "כל", "נכסיי", "נתונין", "לפלוני", "עבדי", "חוץ", "מאחד", "מריבוא", "שבהן"]

abbrev free3202 (reservedFraction : Bool) : Bool := !reservedFraction

theorem textualCase  :
    ((words.drop 0).take 4 = ["לעולם", "הוא", "בן", "חורין"]) ∧
    (free3202 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["חוץ", "מאחד", "מריבוא", "שבהן"]) ∧
    (free3202 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExceptOneTenThousandth
