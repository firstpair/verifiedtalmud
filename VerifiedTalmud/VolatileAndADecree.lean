import VerifiedTalmud.Catalog
/-! 26a:1. Two reasons. One reason and another. -/
namespace Talmud.VolatileAndADecree
open Catalog

def words : List String := ["לימא", "מר", "מפני", "שהוא", "עף", "חדא", "ועוד", "קאמר", "חדא", "מפני", "שהוא", "עף", "ועוד", "גזירה", "שמא", "יסתפק", "ממנו"]

abbrev reasons3033 : List String := ["volatile","lest he take from it"]

theorem textualCase  :
    ((words.drop 0).take 5 = ["לימא", "מר", "מפני", "שהוא", "עף"]) ∧
    (reasons3033.head? = some "volatile") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["חדא", "ועוד", "קאמר"]) ∧
    (reasons3033.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VolatileAndADecree
