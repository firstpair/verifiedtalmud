import VerifiedTalmud.Catalog
/-! 11a:1. Explained. Asked. -/
namespace Talmud.ShammaisReasonExplained
open Catalog

def words : List String := ["גמ׳", "בשלמא", "ב\"ה", "קא", "מפרשי", "טעמייהו", "וטעמא", "דב\"ש", "אלא", "ב\"ש", "מ\"ט", "לא", "אמרי", "כב\"ה"]

abbrev explained3840 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["בשלמא", "ב\"ה", "קא", "מפרשי", "טעמייהו"]) ∧
    (explained3840 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["אלא", "ב\"ש", "מ\"ט", "לא", "אמרי", "כב\"ה"]) ∧
    (explained3840 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShammaisReasonExplained
