import VerifiedTalmud.Catalog
/-! 31a:3–5. The first flag marks a student who sees the poor man’s point, the second silence. Keeping silent violates “distance yourself from a false matter.” The first flag marks that he saw the loan, the second that he relies only on trust in his teacher. He may not join. -/
namespace Talmud.StudentsDistanceFromFalsehood
open Catalog

def paragraph3 : List String := ["מנין", "לתלמיד", "שיושב", "לפני", "רבו", "ורואה", "זכות", "לעני", "וחוב", "לעשיר", "מנין", "שלא", "ישתוק", "תלמוד", "לומר", "(שמות", "כג,", "ז)", "מדבר", "שקר", "תרחק"]
def paragraph4 : List String := ["מנין", "לתלמיד", "שרואה", "את", "רבו", "שטועה", "בדין", "שלא", "יאמר", "אמתין", "לו", "עד", "שיגמרנו", "ואסתרנו", "ואבננו", "משלי", "כדי", "שיקרא", "הדין", "על", "שמי", "ת\"ל", "מדבר", "שקר", "תרחק"]
def paragraph5 : List String := ["מנין", "לתלמיד", "שאמר", "לו", "רבו", "יודע", "אתה", "בי", "שאם", "נותנין", "לי", "מאה", "מנה", "איני", "מבדה", "מנה", "יש", "לי", "אצל", "פלוני", "ואין", "לי", "עליו", "אלא", "עד", "אחד", "מנין", "שלא", "יצטרף", "עמו", "תלמוד", "לומר", "מדבר", "שקר", "תרחק"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev violates (seesPoint keepsSilent : Bool) : Bool := seesPoint && keepsSilent
abbrev mayTestify (sawEvent trustOnly : Bool) : Bool := sawEvent && !trustOnly

theorem textualCase  :
    ((words.drop 5).take 5 = ["ורואה", "זכות", "לעני", "וחוב", "לעשיר"]) ∧
    (violates true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 72).take 4 = ["מנין", "שלא", "יצטרף", "עמו"]) ∧
    (mayTestify false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StudentsDistanceFromFalsehood
