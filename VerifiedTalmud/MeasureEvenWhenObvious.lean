import VerifiedTalmud.Catalog
/-! 14b:1. The flag says whether the closest city is obvious. Still measure. -/
namespace Talmud.MeasureEvenWhenObvious
open Catalog

def words : List String := ["בעליל", "לעיר", "צריך", "לעסוק", "במדידה"]

abbrev measure2775 (obvious : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["בעליל", "לעיר"]) ∧
    (measure2775 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["צריך", "לעסוק", "במדידה"]) ∧
    (measure2775 true = true ∧ measure2775 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasureEvenWhenObvious
