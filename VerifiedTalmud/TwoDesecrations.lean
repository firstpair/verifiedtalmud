import VerifiedTalmud.Catalog
/-! 46a:1. Two. Leftover and impurity. -/
namespace Talmud.TwoDesecrations
open Catalog

def words : List String := ["בשני", "חילולין", "הכתוב", "מדבר", "אחד", "פסול", "נותר", "ואחד", "פסול", "טומאה:"]

abbrev kinds5237 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["בשני", "חילולין", "הכתוב", "מדבר"]) ∧
    (kinds5237 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["אחד", "פסול", "נותר", "ואחד", "פסול", "טומאה:"]) ∧
    (kinds5237 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDesecrations
