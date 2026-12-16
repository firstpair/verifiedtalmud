import VerifiedTalmud.Catalog
/-! 105b:10. The angel of poverty expects some crumbs to remain because individual collection will miss some. Quantities count crumbs in the grass. The narrative describes removal of the grass together with all remaining crumbs. None need be picked up individually. -/
namespace Talmud.TheCrumbsAmongTheGrass
open Catalog

def words : List String := ["ההוא", "גברא", "דהוה", "מהדר", "עליה", "שרא", "דעניותא", "ולא", "הוה", "יכיל", "ליה", "דקא", "זהיר", "אנשוורא", "טובא", "יומא", "חד", "כרך", "ליפתא", "איבלי", "אמר", "השתא", "ודאי", "נפל", "בידאי", "בתר", "דאכיל", "אייתי", "מרא", "עקרינהו", "ליבלי", "שדינהו", "לנהרא", "שמעיה", "דקאמר", "ווי", "דאפקיה", "ההוא", "גברא", "מביתיה"]

abbrev left345 (fallen collected removedWithGrass : Nat) := fallen - collected - removedWithGrass

theorem textualCase (c f : Nat) :
    ((words.drop 17).take 8 = ["כרך", "ליפתא", "איבלי", "אמר", "השתא", "ודאי", "נפל", "בידאי"]) ∧
    (c < f → 0 < left345 f c 0) := by
  refine ⟨by decide, ?_⟩
  unfold left345
  omega

theorem consequence (f c : Nat) :
    ((words.drop 29).take 4 = ["עקרינהו", "ליבלי", "שדינהו", "לנהרא"]) ∧
    (left345 f c (f-c) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold left345
  omega

end Talmud.TheCrumbsAmongTheGrass
