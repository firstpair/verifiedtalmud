import VerifiedTalmud.Catalog
/-! 99b:1. Measure both parts in handbreadths. Natural subtraction gives zero for an already deep well. Hold the total fixed and compare only the combined height condition. -/
namespace Talmud.RimHeightAndWellDepth
open Catalog

def words : List String := ["אלא", "אם", "כן", "עשו", "לה", "מחיצה", "גבוה", "י'", "טפחים", "ואין", "שותין", "הימנה", "בשבת", "אא\"כ", "הכניס", "לה", "ראשו", "ורובו", "ובור", "וחוליתה", "מצטרפין", "לעשר'"]

abbrev reaches65 (depth rim : Nat) := 10 ≤ depth + rim

theorem textualCase (d r : Nat) :
    ((words.drop 18).take 4 = ["ובור", "וחוליתה", "מצטרפין", "לעשר'"]) ∧
    (reaches65 d r ↔ 10 - d ≤ r) := by
  refine ⟨by decide, ?_⟩
  unfold reaches65
  omega

theorem consequence (d r : Nat) :
    ((words.drop 5).take 4 = ["מחיצה", "גבוה", "י'", "טפחים"] ∧
     (words.drop 18).take 4 = ["ובור", "וחוליתה", "מצטרפין", "לעשר'"]) ∧
    (reaches65 d (r+1) ↔ reaches65 (d+1) r) := by
  refine ⟨by decide, ?_⟩
  unfold reaches65
  omega

end Talmud.RimHeightAndWellDepth
