import VerifiedTalmud.Catalog
/-! 10a:7–9. Sins committed before his anointing are excluded, whatever else holds. The verse settles it: when he sinned as anointed he brings his bull; when he sinned as a commoner he does not. No sage is named in the cited paragraphs. -/
namespace Talmud.AnointedPriestAndEarlierSins
open Catalog

def paragraph7 : List String := ["גמ׳", "מה\"מ", "דתנו", "רבנן", "(ויקרא", "ד,", "ג)", "אם", "הכהן", "המשיח", "יחטא", "(לאשמת)", "פרט", "לקודמות"]
def paragraph8 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "נשיא", "שמביא", "בשגגת", "מעשה", "אין", "מביא", "על", "הקודמות", "משיח", "שאין", "מביא", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה", "אינו", "דין", "שלא", "יביא", "על", "הקודמות"]
def paragraph9 : List String := ["לא", "אם", "אמרת", "בנשיא", "שכן", "אין", "מביא", "חטאתו", "משעבר", "תאמר", "במשיח", "שמביא", "חטאתו", "משעבר", "הואיל", "ומביא", "חטאתו", "משעבר", "יביא", "על", "הקודמות", "תלמוד", "לומר", "המשיח", "יחטא", "חטא", "כשהוא", "משיח", "מביא", "כשהוא", "הדיוט", "אינו", "מביא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev bringsForSin (sinnedAsAnointed sinnedBefore : Bool) := sinnedAsAnointed && !sinnedBefore

theorem textualCase (a : Bool) :
    ((words.drop 12).take 2 = ["פרט", "לקודמות"]) ∧
    (bringsForSin a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    ((words.drop 69).take 7 = ["כשהוא", "משיח", "מביא", "כשהוא", "הדיוט", "אינו", "מביא"]) ∧
    (bringsForSin s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AnointedPriestAndEarlierSins
