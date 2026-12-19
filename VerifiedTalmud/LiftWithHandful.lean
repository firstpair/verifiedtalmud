import VerifiedTalmud.Catalog
/-! 61a:4. Asked. Handful. -/
namespace Talmud.LiftWithHandful
open Catalog

def words : List String := ["והרים", "יכול", "בכלי", "תלמוד", "לומר", "(ויקרא", "ו,", "ח)", "והרים", "ממנו", "בקומצו", "מה", "הרמה", "האמור", "להלן", "בקומצו", "אף", "הרמה", "האמור", "כאן", "בקומצו:"]

abbrev vessel5426 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["והרים", "יכול", "בכלי"]) ∧
    (vessel5426 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["אף", "הרמה", "האמור", "כאן", "בקומצו:"]) ∧
    (vessel5426 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiftWithHandful
