import VerifiedTalmud.Catalog
/-! 81a:1. The flag says whether ab initio. No. -/
namespace Talmud.NoSeparatingForLeftovers
open Catalog

def words : List String := ["וכי", "מפרישין", "תחלה", "למותרות"]

abbrev separates3436 (abInitio : Bool) : Bool := !abInitio

theorem textualCase  :
    ((words.drop 0).take 2 = ["וכי", "מפרישין"]) ∧
    (separates3436 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["תחלה", "למותרות"]) ∧
    (separates3436 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoSeparatingForLeftovers
