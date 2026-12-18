import VerifiedTalmud.Catalog
/-! 27b:1. One grain of dirt. It increases. -/
namespace Talmud.GrainOfDirtIncreasesTheMeasure
open Catalog

def words : List String := ["פרידה", "אחת", "עפר", "(ונפיל)", "ליה", "שיעורא"]

abbrev measure3102 (dust dirt : Nat) : Nat := dust + dirt

theorem textualCase  :
    ((words.drop 0).take 3 = ["פרידה", "אחת", "עפר"]) ∧
    (measure3102 10 1 = 11) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["ליה", "שיעורא"]) ∧
    (measure3102 10 1 > 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrainOfDirtIncreasesTheMeasure
