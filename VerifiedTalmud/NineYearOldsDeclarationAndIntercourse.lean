import VerifiedTalmud.Catalog
/-! 96a:10–11. A declaration disqualifies only when it comes first; the first flag marks intercourse, the second that the act comes last. Rav Zevid, cited with an abbreviated patronymic, is not modeled. Intercourse disqualifies whether first or last. -/
namespace Talmud.NineYearOldsDeclarationAndIntercourse
open Catalog

def paragraph10 : List String := ["בן", "תשע", "שנים", "וכו':", "בן", "תשע", "שנים", "ויום", "אחד", "תחלה", "פסיל", "בסוף", "לא", "פסיל", "והתני", "רב", "זביד", "ב\"ר", "אושעיא", "העושה", "מאמר", "ביבמתו", "ואח\"כ", "בא", "אחיו", "שהוא", "בן", "ט'", "שנים", "ויום", "אחד", "עליה", "פסלה"]
def paragraph11 : List String := ["אמרי", "ביאה", "פסיל", "אפילו", "בסוף", "מאמר", "תחלה", "פסיל", "בסוף", "לא", "פסיל", "וביאה", "אפילו", "בסוף", "פסיל", "והא", "קתני", "אלא", "שהוא", "פוסל", "תחלה", "והן", "תחלה", "וסוף", "כיצד", "בן", "תשע", "שנים", "ויום", "אחד", "שבא", "על", "יבמתו", "וכו'"]

def words : List String := paragraph10 ++ paragraph11
abbrev disqualifies (isIntercourse atEnd : Bool) := isIntercourse || !atEnd

theorem textualCase (e : Bool) :
    ((words.drop 9).take 5 = ["תחלה", "פסיל", "בסוף", "לא", "פסיל"]) ∧
    (disqualifies false e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 44).take 4 = ["וביאה", "אפילו", "בסוף", "פסיל"]) ∧
    (disqualifies true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NineYearOldsDeclarationAndIntercourse
