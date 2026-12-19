import VerifiedTalmud.Catalog
/-! 3b:7–8. The flag says whether after dark. Reasonable. -/
namespace Talmud.DayVersusNightPenalty
open Catalog

def paragraph7 : List String := ["ואיבעית", "אימא", "אידי", "ואידי", "למטה", "מעשרה", "ולאו", "ככרמלית", "דמיא", "ולא", "קשיא", "כאן", "מבעוד", "יום", "כאן", "משחשיכה", "מבעוד", "יום", "לא", "קנסוה", "רבנן", "משחשיכה", "קנסוה", "רבנן"]
def paragraph8 : List String := ["אדרבה", "איפכא", "מסתברא", "מבעוד", "יום", "דאי", "שדי", "ליה", "לא", "אתי", "לידי", "חיוב", "חטאת", "ליקנסו'", "רבנן", "מחשיכ'", "דאי", "שדי", "ליה", "אתי", "בהו", "לידי", "חיוב", "חטאת", "לא", "ליקנסו'", "רבנן"]

def words : List String := paragraph7 ++ paragraph8
abbrev penalized4370 (night : Bool) : Bool := night

theorem textualCase  :
    ((words.drop 16).take 8 = ["מבעוד", "יום", "לא", "קנסוה", "רבנן", "משחשיכה", "קנסוה", "רבנן"]) ∧
    (penalized4370 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 3 = ["אדרבה", "איפכא", "מסתברא"]) ∧
    (penalized4370 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DayVersusNightPenalty
