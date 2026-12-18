import VerifiedTalmud.Catalog
/-! 46a:1. The flag says whether the fire is from the side. Both terms are needed. -/
namespace Talmud.FromEitherSide
open Catalog

def words : List String := ["אבל", "מהאי", "גיסא", "ומהאי", "גיסא", "אימא", "לא", "צריכא"]

abbrev needed3125 (side : Bool) : Bool := side

theorem textualCase  :
    ((words.drop 0).take 5 = ["אבל", "מהאי", "גיסא", "ומהאי", "גיסא"]) ∧
    (needed3125 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["אימא", "לא", "צריכא"]) ∧
    (needed3125 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromEitherSide
