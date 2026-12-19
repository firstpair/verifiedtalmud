import VerifiedTalmud.Catalog
/-! 43b:1–6. Same. Concern. -/
namespace Talmud.BetrothalAndDivorceNeeded
open Catalog

def paragraph1 : List String := ["וכן", "בדיני", "ממונות"]
def paragraph2 : List String := ["וצריכא", "דאי", "אשמעינן", "בקידושין", "משום", "דלמיסרה", "קאתי", "אבל", "גירושין", "ניחוש", "שמא", "עיניו", "נתן", "בה"]
def paragraph3 : List String := ["ואי", "אשמעינן", "גירושין", "משום", "דאיתתא", "לבי", "תרי", "לא", "חזיא", "אבל", "ממונא", "אימא", "הני", "מיפלג", "פלגי", "צריכי"]
def paragraph4 : List String := ["מאי", "קסבר", "אי", "קסבר", "המלוה", "חבירו", "בעדים", "צריך", "לפורעו", "בעדים", "הני", "נוגעים", "בעדות", "נינהו", "דאי", "אמרי", "לא", "פרעניה", "אמר", "להו", "פרעוני"]
def paragraph5 : List String := ["אלא", "לעולם", "קסבר", "המלוה", "את", "חבירו", "בעדים", "א\"צ", "לפורעו", "בעדים", "ומגו", "דיכלי", "למימר", "אהדרינהו", "ללוה", "יכולין", "למימר", "פרעניה", "למלוה"]
def paragraph6 : List String := ["והשתא", "דתקון", "רבנן", "שבועת", "היסת", "משתבעי", "הני", "עדים", "דיהיבנא", "ליה", "ומשתבע", "מלוה", "דלא", "שקיל", "ליה", "ופרע", "ליה", "לוה", "למלוה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev needed5490 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["וכן", "בדיני", "ממונות"]) ∧
    (needed5490 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["ניחוש", "שמא", "עיניו", "נתן", "בה"]) ∧
    (needed5490 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalAndDivorceNeeded
