import VerifiedTalmud.Catalog
/-! 55a:1. Leniencies only. No. -/
namespace Talmud.TaughtLeniencies
open Catalog

def words : List String := ["תנא", "קולי", "קולי", "קתני:"]

abbrev exhaustive3441 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["תנא", "קולי"]) ∧
    (exhaustive3441 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["קולי", "קתני:"]) ∧
    (exhaustive3441 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TaughtLeniencies
