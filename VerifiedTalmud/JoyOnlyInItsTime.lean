import VerifiedTalmud.Catalog
/-! 5a:1. Observed. Only in its time. -/
namespace Talmud.JoyOnlyInItsTime
open Catalog

def words : List String := ["שמחה", "אינה", "נוהגת", "אלא", "בזמנה"]

abbrev onlyInTime3843 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["שמחה"]) ∧
    (onlyInTime3843 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["אינה", "נוהגת", "אלא", "בזמנה"]) ∧
    (onlyInTime3843 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JoyOnlyInItsTime
