import VerifiedTalmud.Catalog
/-! 72a:12–13. The flag says whether it is applied stringently. He may be a woman, and a woman cannot betroth a woman. -/
namespace Talmud.TumtumBetrothalStringent
open Catalog

def paragraph12 : List String := ["אמר", "מר", "טומטום", "אינו", "אוכל", "בתרומה", "נשיו", "ועבדיו", "אוכלים", "נשיו", "לטומטום", "מנא", "ליה", "אילימא", "דקדיש", "דתניא", "טומטום", "שקידש", "קדושיו", "קדושין", "נתקדש", "קדושיו", "קדושין"]
def paragraph13 : List String := ["אימר", "דאמר", "לחומרא", "לקולא", "מי", "אמרינן", "ספק", "אשה", "הוא", "ואין", "אשה", "מקדשת", "אשה"]

def words : List String := paragraph12 ++ paragraph13
abbrev valid2366 (stringency : Bool) : Bool := stringency

theorem textualCase  :
    ((words.drop 16).take 4 = ["טומטום", "שקידש", "קדושיו", "קדושין"]) ∧
    (valid2366 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 10 = ["לקולא", "מי", "אמרינן", "ספק", "אשה", "הוא", "ואין", "אשה", "מקדשת", "אשה"]) ∧
    (valid2366 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TumtumBetrothalStringent
