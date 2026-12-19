import VerifiedTalmud.Catalog
/-! 8b:1. Not cover. Has. -/
namespace Talmud.HasEarthReady
open Catalog

def words : List String := ["והא", "מדקתני", "סיפא", "ואם", "שחטו", "אין", "מכסין", "את", "דמו", "מכלל", "(דרישא)", "בדאית", "ליה", "עסקינן"]

abbrev hasEarth5533 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["ואם", "שחטו", "אין", "מכסין", "את", "דמו"]) ∧
    (hasEarth5533 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["בדאית", "ליה", "עסקינן"]) ∧
    (hasEarth5533 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HasEarthReady
