import VerifiedTalmud.Catalog
/-! 37b:1. Restrict to the disputed wing test, excluding the long-headed case. The extra margin is a parameter in doubled measurement units. No numerical cutoff for noticeable is asserted. Compare arbitrary nonnegative margins on the same measurements. -/
namespace Talmud.BareAndNoticeableWingCoverage
open Catalog

def words : List String := ["סוסביל", "בראשו", "ארוך", "כ\"ע", "לא", "פליגי", "דאסור", "והכא", "בכנפיו", "חופין", "את", "רובו", "על", "ידי", "הדחק", "קמיפלגי", "מר", "סבר", "רובא", "כל", "דהו", "בעינן", "ומר", "סבר", "רובא", "דמנכר", "בעינן:"]

abbrev enough73 (margin covered total : Nat) := total + margin < 2 * covered

theorem textualCase (c t m : Nat) :
    ((words.drop 8).take 8 = ["בכנפיו", "חופין", "את", "רובו", "על", "ידי", "הדחק", "קמיפלגי"] ∧
     (words.drop 18).take 9 = ["רובא", "כל", "דהו", "בעינן", "ומר", "סבר", "רובא", "דמנכר", "בעינן:"]) ∧
    ((enough73 0 c t ∧ ¬ enough73 m c t) ↔ t < 2*c ∧ 2*c ≤ t+m) := by
  refine ⟨by decide, ?_⟩
  unfold enough73
  omega

theorem consequence (m c t : Nat) :
    ((words.drop 16).take 6 = ["מר", "סבר", "רובא", "כל", "דהו", "בעינן"] ∧
     (words.drop 22).take 5 = ["ומר", "סבר", "רובא", "דמנכר", "בעינן:"]) ∧
    (enough73 m c t → enough73 0 c t) := by
  refine ⟨by decide, ?_⟩
  unfold enough73
  omega

end Talmud.BareAndNoticeableWingCoverage
