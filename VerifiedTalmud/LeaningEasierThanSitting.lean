import VerifiedTalmud.Catalog
/-! 111b:1. The flag says whether one leans. Easier. -/
namespace Talmud.LeaningEasierThanSitting
open Catalog

def words : List String := ["שאין", "בה", "סמיכה", "עמידה", "שיש", "בה", "סמיכה", "נוחה", "הימנה"]

abbrev easier3645 (support : Bool) : Bool := support

theorem textualCase  :
    ((words.drop 0).take 3 = ["שאין", "בה", "סמיכה"]) ∧
    (easier3645 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["עמידה", "שיש", "בה", "סמיכה", "נוחה", "הימנה"]) ∧
    (easier3645 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeaningEasierThanSitting
