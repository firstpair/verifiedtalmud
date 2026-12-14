import VerifiedTalmud.Catalog
/-! 16b:16–17. Code the governor as true and Heaven as false, once for the intended referent and once for the one understood. The flag records accepting consolation, which the paragraph denies. The names in this span appear only as abbreviations and are not modeled. -/
namespace Talmud.JudgeMisunderstood
open Catalog

def paragraph16 : List String := ["אמר", "לו", "נאמן", "עלי", "הדיין", "כסבור", "אותו", "הגמון", "עליו", "הוא", "אומר", "והוא", "לא", "אמר", "אלא", "כנגד", "אביו", "שבשמים", "אמר", "לו", "הואיל", "והאמנתי", "עליך", "דימוס", "פטור", "אתה"]
def paragraph17 : List String := ["כשבא", "לביתו", "נכנסו", "תלמידיו", "אצלו", "לנחמו", "ולא", "קיבל", "עליו", "תנחומין", "אמר", "לו", "ר\"ע", "רבי", "תרשיני", "לומר", "דבר", "אחד", "ממה", "שלימדתני", "אמר", "לו", "אמור", "אמר", "לו", "רבי", "שמא", "מינות", "בא", "לידך"]

def words : List String := paragraph16 ++ paragraph17
abbrev sameReferent (meant heard : Bool) := meant == heard
abbrev consoled (accepted : Bool) := accepted

theorem textualCase (m h : Bool) :
    ((words.drop 5).take 6 = ["כסבור", "אותו", "הגמון", "עליו", "הוא", "אומר"] ∧
     (words.drop 11).take 7 = ["והוא", "לא", "אמר", "אלא", "כנגד", "אביו", "שבשמים"]) ∧
    (sameReferent m h = true ↔ m = h) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

theorem consequence (a : Bool) :
    ((words.drop 32).take 4 = ["ולא", "קיבל", "עליו", "תנחומין"]) ∧
    (consoled a = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.JudgeMisunderstood
