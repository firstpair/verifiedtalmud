import VerifiedTalmud.Catalog
/-! 31a:1. Years. Greatest. -/
namespace Talmud.SixYearsProtest
open Catalog

def words : List String := ["אבל", "שית", "אין", "לך", "מחאה", "גדולה", "מזו:"]

abbrev protest5573 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אבל", "שית"]) ∧
    (protest5573 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["אין", "לך", "מחאה", "גדולה", "מזו:"]) ∧
    (protest5573 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixYearsProtest
