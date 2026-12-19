import VerifiedTalmud.Catalog
/-! 17b:1. Same. Same. -/
namespace Talmud.EatingOrBurningIntent
open Catalog

def words : List String := ["דלא", "שנא", "כי", "מחשב", "בלשון", "אכילה", "למזבח", "ול\"ש", "כי", "מחשב", "בלשון", "הקטרה", "למזבח"]

abbrev same5361 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["דלא", "שנא", "כי", "מחשב", "בלשון", "אכילה", "למזבח"]) ∧
    (same5361 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ול\"ש", "כי", "מחשב", "בלשון", "הקטרה", "למזבח"]) ∧
    (same5361 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EatingOrBurningIntent
