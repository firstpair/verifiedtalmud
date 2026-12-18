import VerifiedTalmud.Catalog
/-! 28a:17. A poor person who defiled the Temple; the flag says whether he became rich. He brings the offering of the rich. -/
namespace Talmud.PoorDefilerBecameRich
open Catalog

def words : List String := ["מיתיבי", "מטמא", "מקדש", "עני", "שהפריש", "מעות", "לקינו", "והעשיר"]

abbrev animal2523 (enriched : Bool) : Bool := enriched

theorem textualCase  :
    ((words.drop 1).take 3 = ["מטמא", "מקדש", "עני"]) ∧
    (animal2523 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["שהפריש", "מעות", "לקינו", "והעשיר"]) ∧
    (animal2523 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoorDefilerBecameRich
