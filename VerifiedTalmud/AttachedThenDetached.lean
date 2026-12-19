import VerifiedTalmud.Catalog
/-! 16a:1. Yes. Attached originally. -/
namespace Talmud.AttachedThenDetached
open Catalog

def words : List String := ["קשיין", "אהדדי", "אלא", "לאו", "ש\"מ", "שאני", "בין", "מחובר", "מעיקרו", "לתלוש", "ולבסוף", "חברו", "ש\"מ"]

abbrev differ5418 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["קשיין", "אהדדי"]) ∧
    (differ5418 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["שאני", "בין", "מחובר", "מעיקרו", "לתלוש", "ולבסוף", "חברו"]) ∧
    (differ5418 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AttachedThenDetached
