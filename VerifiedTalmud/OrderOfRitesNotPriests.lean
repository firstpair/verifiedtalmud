import VerifiedTalmud.Catalog
/-! 7a:13–14. Handful, vessel, conveying, burning. Lists rites, not order of priests. -/
namespace Talmud.OrderOfRitesNotPriests
open Catalog

def paragraph13 : List String := ["איתביה", "זה", "הכלל", "כל", "הקומץ", "ונותן", "בכלי", "המוליך", "והמקטיר", "לאכול", "דבר", "שדרכו", "לאכול", "וכו'"]
def paragraph14 : List String := ["ואילו", "מגביה", "לא", "קתני", "תנא", "סדר", "עבודות", "נקיט", "ולא", "סדר", "כהנים"]

def words : List String := paragraph13 ++ paragraph14
abbrev listedInMishna4448 (disqualifyingRite : Bool) : Bool := disqualifyingRite

theorem textualCase  :
    ((words.drop 3).take 6 = ["כל", "הקומץ", "ונותן", "בכלי", "המוליך", "והמקטיר"]) ∧
    (listedInMishna4448 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["סדר", "עבודות", "נקיט", "ולא", "סדר", "כהנים"]) ∧
    (listedInMishna4448 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrderOfRitesNotPriests
