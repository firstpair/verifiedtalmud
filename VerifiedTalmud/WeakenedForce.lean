import VerifiedTalmud.Catalog
/-! 78a:1. Go downward. Weakened force. -/
namespace Talmud.WeakenedForce
open Catalog

def words : List String := ["ואי", "לאו", "כחו", "הוא", "תיזיל", "לתחת", "אלא", "כח", "כחוש", "הוא"]

abbrev weakened4063 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואי", "לאו", "כחו", "הוא", "תיזיל", "לתחת"]) ∧
    (weakened4063 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אלא", "כח", "כחוש", "הוא"]) ∧
    (weakened4063 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeakenedForce
