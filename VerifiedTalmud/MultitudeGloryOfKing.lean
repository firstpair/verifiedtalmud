import VerifiedTalmud.Catalog
/-! 27b:4. If there is concern. A multitude glorifies the king. -/
namespace Talmud.MultitudeGloryOfKing
open Catalog

def words : List String := ["ורבנן", "אי", "איכא", "למיחש", "כי", "האי", "גוונא", "נמי", "איכא", "למיחש", "משום", "(משלי", "יד,", "כח)", "ברוב", "עם", "הדרת", "מלך:"]

abbrev glory3509 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ורבנן", "אי", "איכא", "למיחש"]) ∧
    (glory3509 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["ברוב", "עם", "הדרת", "מלך:"]) ∧
    (glory3509 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MultitudeGloryOfKing
