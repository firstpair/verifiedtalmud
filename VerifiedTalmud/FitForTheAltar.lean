import VerifiedTalmud.Catalog
/-! 12b:11. Yes. For the altar. -/
namespace Talmud.FitForTheAltar
open Catalog

def words : List String := ["מתני׳", "כל", "הראוי", "למזבח"]

abbrev altar4520 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מתני׳", "כל"]) ∧
    (altar4520 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["הראוי", "למזבח"]) ∧
    (altar4520 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitForTheAltar
