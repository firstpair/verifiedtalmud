import VerifiedTalmud.Catalog
/-! 41a:13–15. The baraita follows the tanna who holds that once she was forbidden to him for a moment, she is forbidden forever. The first flag marks such a moment, the second her later permission. If his yevama died he is permitted to his wife; if his wife died, the yevama performs ḥalitza and not levirate marriage. -/
namespace Talmud.ForbiddenOnceForbiddenForever
open Catalog

def paragraph13 : List String := ["אישתיק", "לבתר", "דנפק", "אמר", "אמאי", "לא", "אמרת", "ליה", "רבי", "אלעזר", "היא", "דאמר", "כיון", "שעמדה", "עליו", "שעה", "אחת", "באיסור", "נאסרה", "עליו", "עולמית"]
def paragraph14 : List String := ["הדר", "אמר", "אימור", "דא\"ר", "אלעזר", "היכא", "דלא", "חזיא", "בשעת", "נפילה", "אבל", "היכא", "דחזיא", "בשעת", "נפילה", "מי", "אמר"]
def paragraph15 : List String := ["הדר", "אמר", "אין", "והתניא", "רבי", "אלעזר", "אומר", "מתה", "יבמתו", "מותר", "באשתו", "מתה", "אשתו", "אותה", "יבמה", "חולצת", "ולא", "מתיבמת"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayYibbum (forbiddenOnce laterPermitted : Bool) : Bool := !forbiddenOnce
abbrev wifePermitted (yevamaDied wifeDied : Bool) : Bool := yevamaDied && !wifeDied

theorem textualCase (l : Bool) :
    ((words.drop 12).take 9 = ["כיון", "שעמדה", "עליו", "שעה", "אחת", "באיסור", "נאסרה", "עליו", "עולמית"]) ∧
    (mayYibbum true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    ((words.drop 45).take 4 = ["מתה", "יבמתו", "מותר", "באשתו"]) ∧
    (wifePermitted true false = true ∧ mayYibbum true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForbiddenOnceForbiddenForever
