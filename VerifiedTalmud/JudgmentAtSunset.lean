import VerifiedTalmud.Catalog
/-! 14b:14–15. Verdict at sunset. At sunset. -/
namespace Talmud.JudgmentAtSunset
open Catalog

def paragraph14 : List String := ["אלא", "לעיוני", "בדיניה", "ה\"נ", "לעיוני", "בדיניה", "א\"ל", "אם", "כן", "נמצאת", "מענה", "את", "דינו"]
def paragraph15 : List String := ["אתו", "מצפרא", "ומעייני", "בדיניה", "ועיילי", "ואכלי", "ושתו", "כולי", "יומא", "והדר", "אתו", "בשקיעת", "החמה", "וגמרינן", "לדיניה", "וקטלו", "ליה"]

def words : List String := paragraph14 ++ paragraph15
abbrev verdictTime3292 : String := "sunset"

theorem textualCase  :
    ((words.drop 6).take 7 = ["א\"ל", "אם", "כן", "נמצאת", "מענה", "את", "דינו"]) ∧
    (verdictTime3292 = "sunset") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["והדר", "אתו", "בשקיעת", "החמה", "וגמרינן", "לדיניה"]) ∧
    (verdictTime3292 = "sunset") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgmentAtSunset
