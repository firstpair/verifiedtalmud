import VerifiedTalmud.Catalog
/-! 38b:8. The flag says whether the admission matches the claim. Exempt. -/
namespace Talmud.JudgesOathThresholds
open Catalog

def words : List String := ["מתני׳", "שבועת", "הדיינין", "הטענה", "שתי", "כסף", "וההודאה", "בשוה", "פרוטה", "ואם", "אין", "ההודאה", "ממין", "הטענה", "פטור"]

abbrev oath3567 (sameKind : Bool) : Bool := sameKind

theorem textualCase  :
    ((words.drop 1).take 8 = ["שבועת", "הדיינין", "הטענה", "שתי", "כסף", "וההודאה", "בשוה", "פרוטה"]) ∧
    (oath3567 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["ואם", "אין", "ההודאה", "ממין", "הטענה", "פטור"]) ∧
    (oath3567 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgesOathThresholds
