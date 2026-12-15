import VerifiedTalmud.Catalog
/-! 37a:15–16. The second order is assimilated to sun preparation. Simultaneity is outside this dichotomy. The reply places this example in the heating-first branch. -/
namespace Talmud.HeatingThePanBeforeAttachingTheDough
open Catalog

def paragraph15 : List String := ["חסורי", "מחסרא", "והכי", "קתני", "בד\"א", "שהרתיח", "ולבסוף", "הדביק", "אבל", "הדביק", "ולבסוף", "הרתיח", "נעשה", "כמי", "שעשאן", "בחמה", "ופטורין"]
def paragraph16 : List String := ["ת\"ש", "יוצאין", "במצה", "הינא", "ובמצה", "העשויה", "באילפס", "הכא", "נמי", "שהרתיח", "ולבסוף", "הדביק"]

def words : List String := paragraph15 ++ paragraph16
abbrev heatFirst62 (heat attach : Nat) := heat < attach
abbrev sunLike62 (heat attach : Nat) := attach < heat

theorem textualCase (h a : Nat) :
    ((words.drop 4).take 13 = ["בד\"א", "שהרתיח", "ולבסוף", "הדביק", "אבל", "הדביק", "ולבסוף", "הרתיח", "נעשה", "כמי", "שעשאן", "בחמה", "ופטורין"]) ∧
    ((heatFirst62 h a ∨ sunLike62 h a) ↔ h ≠ a) := by
  refine ⟨by decide, ?_⟩
  unfold heatFirst62 sunLike62
  omega

theorem consequence (h a : Nat) :
    ((words.drop 18).take 11 = ["יוצאין", "במצה", "הינא", "ובמצה", "העשויה", "באילפס", "הכא", "נמי", "שהרתיח", "ולבסוף", "הדביק"]) ∧
    (heatFirst62 h a → ¬ sunLike62 h a) := by
  refine ⟨by decide, ?_⟩
  unfold heatFirst62 sunLike62
  omega

end Talmud.HeatingThePanBeforeAttachingTheDough
