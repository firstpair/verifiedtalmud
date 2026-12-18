import VerifiedTalmud.Catalog
/-! 79a:1. Fire that needs no fanning. Until their souls are pained. -/
namespace Talmud.UntilNophahAndMedeba
open Catalog

def words : List String := ["עד", "נפח", "עד", "שתבא", "אש", "שאינה", "צריכה", "ניפוח", "עד", "מידבא", "עד", "שתדאיב", "נשמתן", "ואמרי", "לה", "עד", "דעביד", "מאי", "דבעי"]

abbrev readings2719 : List String := ["fire not fanned","souls pained"]

theorem textualCase  :
    ((words.drop 0).take 8 = ["עד", "נפח", "עד", "שתבא", "אש", "שאינה", "צריכה", "ניפוח"]) ∧
    (readings2719.head? = some "fire not fanned") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["עד", "מידבא", "עד", "שתדאיב", "נשמתן"]) ∧
    (readings2719.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilNophahAndMedeba
