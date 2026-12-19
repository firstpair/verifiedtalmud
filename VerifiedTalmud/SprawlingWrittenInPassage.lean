import VerifiedTalmud.Catalog
/-! 17a:15. Sprawling and uncloven. Bodily defects. -/
namespace Talmud.SprawlingWrittenInPassage
open Catalog

def words : List String := ["א\"ל", "רב", "אדא", "לרבא", "והלא", "(ויקרא", "כב,", "כג)", "שרוע", "וקלוט", "כתיב", "בפרשה", "והא", "הני", "פסול", "הגוף", "נינהו"]

abbrev bodyDefect4598 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 4 = ["שרוע", "וקלוט", "כתיב", "בפרשה"]) ∧
    (bodyDefect4598 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["והא", "הני", "פסול", "הגוף", "נינהו"]) ∧
    (bodyDefect4598 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprawlingWrittenInPassage
