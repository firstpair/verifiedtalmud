import VerifiedTalmud.Catalog
/-! 35b:7. The flag says whether it is a festival. No. -/
namespace Talmud.LoweringProduceThroughASkylight
open Catalog

def words : List String := ["מתני׳", "משילין", "פירות", "דרך", "ארובה", "ביו\"ט", "אבל", "לא", "בשבת", "ומכסים", "פירות", "בכלים", "מפני", "הדלף", "וכן", "כדי", "יין", "וכדי", "שמן", "ונותנין", "כלי", "תחת", "הדלף", "בשבת:"]

abbrev permitted3326 (festival : Bool) : Bool := festival

theorem textualCase  :
    ((words.drop 1).take 5 = ["משילין", "פירות", "דרך", "ארובה", "ביו\"ט"]) ∧
    (permitted3326 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["אבל", "לא", "בשבת"]) ∧
    (permitted3326 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoweringProduceThroughASkylight
