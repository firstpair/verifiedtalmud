import VerifiedTalmud.Catalog
/-! 51a:1. As cut. Still needs the palm. -/
namespace Talmud.NeedsThePalm
open Catalog

def words : List String := ["סוף", "סוף", "כל", "העומד", "לגזוז", "כגזוז", "דמי", "דצריכא", "לדיקלא", "קאמינא:"]

abbrev needsTree4202 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["סוף", "סוף", "כל", "העומד", "לגזוז", "כגזוז", "דמי"]) ∧
    (needsTree4202 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["דצריכא", "לדיקלא", "קאמינא:"]) ∧
    (needsTree4202 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedsThePalm
