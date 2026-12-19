import VerifiedTalmud.Catalog
/-! 20a:1. Asked. Sanctify by sighting. -/
namespace Talmud.SanctifyBySighting
open Catalog

def words : List String := ["אלא", "אי", "אמרת", "לעולם", "חסר", "אמאי", "מחללינן", "משום", "דמצוה", "לקדש", "על", "הראייה"]

abbrev sighting3817 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלא", "אי", "אמרת", "לעולם", "חסר"]) ∧
    (sighting3817 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["משום", "דמצוה", "לקדש", "על", "הראייה"]) ∧
    (sighting3817 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SanctifyBySighting
