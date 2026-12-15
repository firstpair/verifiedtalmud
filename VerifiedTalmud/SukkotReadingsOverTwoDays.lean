import VerifiedTalmud.Catalog
/-! 31a:14–15. The portion of the festivals in Leviticus is read on the first day; nowadays, where two days are kept, the same portion is read on the next day. The first flag is that it is the first day; the second that it is the second day kept abroad. Where two days are kept, the day after the Eighth Day of Assembly reads “And this is the blessing”. The first flag is that two days are kept (abroad); the second that it is the day after the last festival day. -/
namespace Talmud.SukkotReadingsOverTwoDays
open Catalog

def paragraph14 : List String := ["יו\"ט", "הראשון", "של", "חג", "קורין", "בפרשת", "מועדות", "שבתורת", "כהנים", "ומפטירין", "(זכריה", "יד,", "א)", "הנה", "יום", "בא", "לה'", "והאידנא", "דאיכא", "תרי", "יומי", "למחר", "מיקרא", "ה\"נ", "קרינן", "אפטורי", "מאי", "מפטירין", "(מלכים", "א", "ח,", "ב)", "ויקהלו", "אל", "המלך", "שלמה"]
def paragraph15 : List String := ["ושאר", "כל", "ימות", "החג", "קורין", "בקרבנות", "החג", "יו\"ט", "האחרון", "קורין", "כל", "הבכור", "מצות", "וחוקים", "ובכור", "ומפטירין", "(מלכים", "א", "ט,", "א)", "ויהי", "ככלות", "שלמה", "למחר", "קורין", "וזאת", "הברכה", "ומפטירין", "(מלכים", "א", "ח,", "כב)", "ויעמד", "שלמה"]

def words : List String := paragraph14 ++ paragraph15
abbrev festivalPortion (firstDay secondDayAbroad : Bool) : Bool := firstDay || secondDayAbroad
abbrev readsVezot (abroad dayAfterLast : Bool) : Bool := abroad && dayAfterLast

theorem textualCase (f s : Bool) :
    ((words.drop 4).take 5 = ["קורין", "בפרשת", "מועדות", "שבתורת", "כהנים"]) ∧
    (festivalPortion true s = true ∧ festivalPortion f true = true ∧ festivalPortion false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (d : Bool) :
    ((words.drop 59).take 4 = ["למחר", "קורין", "וזאת", "הברכה"]) ∧
    (readsVezot true true = true ∧ readsVezot false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SukkotReadingsOverTwoDays
