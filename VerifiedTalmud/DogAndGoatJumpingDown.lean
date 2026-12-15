import VerifiedTalmud.Catalog
/-! 21b:12. The first flag marks a jump from above to below, the second that the jumper is a person or a rooster. A dog or goat that jumped upward is exempt, downward liable. The flags are as before. A person or a rooster that jumped is liable in either direction. -/
namespace Talmud.DogAndGoatJumpingDown
open Catalog

def words : List String := ["תנו", "רבנן", "הכלב", "והגדי", "שדלגו", "ממטה", "למעלה", "פטורין", "מלמעלה", "למטה", "חייבין", "אדם", "ותרנגול", "שדלגו", "בין", "מלמעלה", "למטה", "בין", "מלמטה", "למעלה", "חייבין"]

abbrev liableJump (downward manOrRooster : Bool) : Bool := downward || manOrRooster

theorem textualCase (d : Bool) :
    ((words.drop 2).take 9 = ["הכלב", "והגדי", "שדלגו", "ממטה", "למעלה", "פטורין", "מלמעלה", "למטה", "חייבין"]) ∧
    (liableJump d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 11).take 10 = ["אדם", "ותרנגול", "שדלגו", "בין", "מלמעלה", "למטה", "בין", "מלמטה", "למעלה", "חייבין"]) ∧
    (liableJump d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DogAndGoatJumpingDown
