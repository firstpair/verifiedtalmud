import VerifiedTalmud.Catalog
/-! 16a:22–23. The flag says whether the walk is his own rather than for a mitzva. Only one walking for himself. -/
namespace Talmud.WalkingForAMitzva
open Catalog

def paragraph22 : List String := ["מי", "לא", "עסקינן", "דקאזיל", "לדבר", "מצוה", "ואפילו", "הכי", "אמר", "רחמנא", "ליקרי"]
def paragraph23 : List String := ["אם", "כן", "לימא", "קרא", "בלכת", "מאי", "בלכתך", "שמע", "מינה", "בלכת", "דידך", "הוא", "דמחייבת", "הא", "דמצוה", "פטירת"]

def words : List String := paragraph22 ++ paragraph23
abbrev obligated2270 (ownWalk : Bool) := ownWalk

theorem textualCase  :
    ((words.drop 0).take 6 = ["מי", "לא", "עסקינן", "דקאזיל", "לדבר", "מצוה"]) ∧
    (obligated2270 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["בלכת", "דידך", "הוא", "דמחייבת", "הא", "דמצוה", "פטירת"]) ∧
    (obligated2270 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalkingForAMitzva
