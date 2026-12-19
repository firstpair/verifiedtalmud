import VerifiedTalmud.Catalog
/-! 48a:15. To heirs. Collected in life. -/
namespace Talmud.CollectedDuringLife
open Catalog

def words : List String := ["ת\"ש", "מותר", "המתים", "למתים", "מותר", "המת", "ליורשיו", "הכא", "במאי", "עסקינן", "שגבו", "מחיים"]

abbrev heirs4405 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 3 = ["מותר", "המת", "ליורשיו"]) ∧
    (heirs4405 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 2 = ["שגבו", "מחיים"]) ∧
    (heirs4405 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollectedDuringLife
