import VerifiedTalmud.Catalog
/-! 2b:1. The flag says whether it is new. Even a rain-fed field may be irrigated. -/
namespace Talmud.OldSpringDoesNotCollapse
open Catalog

def words : List String := ["דלמא", "אתי", "לאינפולי", "אבל", "מעיין", "שלא", "יצא", "בתחילה", "דלא", "אתי", "לאינפולי", "אפילו", "בית", "הבעל", "נמי"]

abbrev irrigate3012 (newSpring : Bool) : Bool := !newSpring

theorem textualCase  :
    ((words.drop 0).take 3 = ["דלמא", "אתי", "לאינפולי"]) ∧
    (irrigate3012 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 8 = ["אבל", "מעיין", "שלא", "יצא", "בתחילה", "דלא", "אתי", "לאינפולי"]) ∧
    (irrigate3012 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OldSpringDoesNotCollapse
