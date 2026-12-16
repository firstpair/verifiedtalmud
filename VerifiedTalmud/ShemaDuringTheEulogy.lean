import VerifiedTalmud.Catalog
/-! 19a:19. With the deceased present each slips away separately. Otherwise count one seated group session. In the absence of the deceased the mourner remains silent during seated Shema and justifies judgment during standing prayer. -/
namespace Talmud.ShemaDuringTheEulogy
open Catalog

def words : List String := ["שלפני", "המטה", "ושלאחר", "המטה:", "ת\"ר", "העוסקים", "בהספד", "בזמן", "שהמת", "מוטל", "לפניהם", "נשמטין", "אחד", "אחד", "וקורין", "אין", "המת", "מוטל", "לפניהם", "הן", "יושבין", "וקורין", "והוא", "יושב", "ודומם", "הם", "עומדים", "ומתפללין", "והוא", "עומד", "ומצדיק", "עליו", "את", "הדין", "ואומר", "רבון", "העולמים", "הרבה", "חטאתי", "לפניך", "ולא", "נפרעת", "ממני", "אחד", "מני", "אלף", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתגדור", "פרצותינו", "ופרצות", "כל", "עמך", "בית", "ישראל", "ברחמים"]

abbrev eulogy565 (present : Bool) (n : Nat) := if present then n else min 1 n
abbrev absent565 (standing : Bool) := if standing then ("pray","justify judgment") else ("recite","silent")

theorem textualCase (n : Nat) :
    ((words.drop 7).take 8 = ["בזמן", "שהמת", "מוטל", "לפניהם", "נשמטין", "אחד", "אחד", "וקורין"]) ∧
    (eulogy565 true (n+1) = eulogy565 false (n+1) + n) := by
  refine ⟨by decide, ?_⟩
  simp [eulogy565] <;> omega

theorem consequence  :
    ((words.drop 19).take 15 = ["הן", "יושבין", "וקורין", "והוא", "יושב", "ודומם", "הם", "עומדים", "ומתפללין", "והוא", "עומד", "ומצדיק", "עליו", "את", "הדין"]) ∧
    (absent565 false = ("recite","silent") ∧ absent565 true = ("pray","justify judgment")) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShemaDuringTheEulogy
