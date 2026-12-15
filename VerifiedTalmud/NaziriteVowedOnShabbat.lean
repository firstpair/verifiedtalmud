import VerifiedTalmud.Catalog
/-! 43b:9–10. The first flag marks a vow made on Shabbat or a Festival, the second the day of the vow. A vow made on a weekday took hold, and Shabbat cannot release it. He vowed on Shabbat or a Festival, when the son of David will not come, so wine is permitted that day and forbidden afterwards. -/
namespace Talmud.NaziriteVowedOnShabbat
open Catalog

def paragraph9 : List String := ["דקאי", "אימת", "דקא", "נדר", "אילימא", "דקאי", "בחול", "כיון", "דחל", "עליה", "נזירות", "היכי", "אתיא", "שבתא", "ומפקעא", "ליה"]
def paragraph10 : List String := ["אלא", "דקאי", "בשבתא", "וקא", "נדר", "וביום", "טוב", "וקא", "נדר", "וההוא", "יומא", "דשרי", "ליה", "מיכן", "ואילך", "אסיר", "ליה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev wineAllowed (vowedOnHoliday sameDay : Bool) : Bool := vowedOnHoliday && sameDay

theorem textualCase (d : Bool) :
    ((words.drop 7).take 9 = ["כיון", "דחל", "עליה", "נזירות", "היכי", "אתיא", "שבתא", "ומפקעא", "ליה"]) ∧
    (wineAllowed false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 25).take 7 = ["וההוא", "יומא", "דשרי", "ליה", "מיכן", "ואילך", "אסיר"]) ∧
    (wineAllowed true true = true ∧ wineAllowed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteVowedOnShabbat
