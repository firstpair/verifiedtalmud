import VerifiedTalmud.Catalog
/-! 17a:14. Sun and moon; none can help. Stars and constellations; they too refused. -/
namespace Talmud.SunAndMoonPrayForMe
open Catalog

def words : List String := ["אמר", "חמה", "ולבנה", "בקשו", "עלי", "רחמים", "אמרו", "לו", "עד", "שאנו", "מבקשים", "עליך", "נבקש", "על", "עצמנו", "שנאמר", "(ישעיהו", "כד,", "כג)", "וחפרה", "הלבנה", "ובושה", "החמה", "אמר", "כוכבים", "ומזלות", "בקשו", "עלי", "רחמים", "אמרו", "לו", "עד", "שאנו", "מבקשים", "עליך", "נבקש", "על", "עצמנו", "שנאמר", "(ישעיהו", "לד,", "ד)", "ונמקו", "כל", "צבא", "השמים"]

abbrev helped2716 (asked : String) : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["אמר", "חמה", "ולבנה", "בקשו", "עלי", "רחמים"]) ∧
    (helped2716 "sun and moon" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["אמר", "כוכבים", "ומזלות", "בקשו", "עלי", "רחמים"]) ∧
    (helped2716 "stars" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SunAndMoonPrayForMe
