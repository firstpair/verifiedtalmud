import VerifiedTalmud.Catalog
/-! 60a:15. The flag says whether competitors can do the same. I hand out nuts; you hand out jujubes. -/
namespace Talmud.NutsAndJujubes
open Catalog

def words : List String := ["גמ׳", "מאי", "טעמייהו", "דרבנן", "דאמר", "ליה", "אנא", "מפליגנא", "אמגוזי", "ואת", "פליג", "שיסקי:"]

abbrev fair2663 (othersCan : Bool) : Bool := othersCan

theorem textualCase  :
    ((words.drop 1).take 3 = ["מאי", "טעמייהו", "דרבנן"]) ∧
    (fair2663 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["אנא", "מפליגנא", "אמגוזי", "ואת", "פליג", "שיסקי:"]) ∧
    (fair2663 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NutsAndJujubes
