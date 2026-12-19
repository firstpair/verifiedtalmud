import VerifiedTalmud.Catalog
/-! 51a:1. Not circulating. Gave another. -/
namespace Talmud.SwapUncirculatingCoin
open Catalog

def words : List String := ["זוזא", "מאכא", "בהדיה", "דלא", "נפיק", "תקע", "ליה", "אחרינא", "ויהביה", "ניהליה:"]

abbrev swapped5417 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["זוזא", "מאכא", "בהדיה", "דלא", "נפיק"]) ∧
    (swapped5417 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["תקע", "ליה", "אחרינא", "ויהביה", "ניהליה:"]) ∧
    (swapped5417 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwapUncirculatingCoin
