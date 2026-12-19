import VerifiedTalmud.Catalog
/-! 73b:1. Not usual way. Sin not written. -/
namespace Talmud.NotHerUsualWay
open Catalog

def words : List String := ["משום", "דהאי", "לאו", "אורחיה", "הוא", "והא", "קא", "פגים", "לה", "אבל", "שאר", "עריות", "דאורחייהו", "ולא", "נפיש", "פיגמייהו", "אימא", "לא", "כתב", "רחמנא", "חטא"]

abbrev written4406 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 9 = ["משום", "דהאי", "לאו", "אורחיה", "הוא", "והא", "קא", "פגים", "לה"]) ∧
    (written4406 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["אימא", "לא", "כתב", "רחמנא", "חטא"]) ∧
    (written4406 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotHerUsualWay
