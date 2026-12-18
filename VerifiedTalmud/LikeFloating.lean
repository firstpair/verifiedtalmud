import VerifiedTalmud.Catalog
/-! 45a:22. The flag says whether the word is read literally. Because it is like floating. -/
namespace Talmud.LikeFloating
open Catalog

def words : List String := ["והא", "מפני", "שהוא", "צף", "קאמר", "אימא", "מפני", "שהוא", "כצף"]

abbrev reason2695 (literal : Bool) : String := if literal then "floating" else "like floating"

theorem textualCase  :
    ((words.drop 0).take 5 = ["והא", "מפני", "שהוא", "צף", "קאמר"]) ∧
    (reason2695 true = "floating") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["אימא", "מפני", "שהוא", "כצף"]) ∧
    (reason2695 false = "like floating") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeFloating
