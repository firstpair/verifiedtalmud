import VerifiedTalmud.Catalog
/-! 11a:18. Fingers spread over the palm. The flag says whether oil is off; then invalid. -/
namespace Talmud.HandfulWithSpreadFingers
open Catalog

def words : List String := ["מתני׳", "כיצד", "הוא", "עושה", "פושט", "את", "אצבעותיו", "על", "פס", "ידו", "ריבה", "שמנה", "חסר", "שמנה", "חיסר", "לבונתה", "פסולה:"]

abbrev valid3786 (excessOil : Bool) : Bool := !excessOil

theorem textualCase  :
    ((words.drop 0).take 10 = ["מתני׳", "כיצד", "הוא", "עושה", "פושט", "את", "אצבעותיו", "על", "פס", "ידו"]) ∧
    (valid3786 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["ריבה", "שמנה", "חסר", "שמנה", "חיסר", "לבונתה", "פסולה:"]) ∧
    (valid3786 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulWithSpreadFingers
