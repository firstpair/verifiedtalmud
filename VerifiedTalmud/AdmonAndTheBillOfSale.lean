import VerifiedTalmud.Catalog
/-! 110a:1–2. The flag says whether money is given before the deed. All agree. -/
namespace Talmud.AdmonAndTheBillOfSale
open Catalog

def paragraph1 : List String := ["מתני׳", "המוציא", "שטר", "חוב", "על", "חברו", "והלה", "הוציא", "שמכר", "לו", "את", "השדה", "אדמון", "אומר", "יכול", "הוא", "שיאמר", "אילו", "הייתי", "חייב", "לך", "היה", "לך", "להפרע", "את", "שלך", "כשמכרת", "לי", "את", "השדה", "וחכ\"א", "זה", "היה", "פקח", "שמכר", "לו", "את", "הקרקע", "מפני", "שהוא", "יכול", "למשכנו:"]
def paragraph2 : List String := ["גמ׳", "מ\"ט", "דרבנן", "שפיר", "קאמר", "אדמון", "באתרא", "דיהבי", "זוזי", "והדר", "כתבי", "שטרא", "כ\"ע", "לא", "פליגי", "דמצי", "א\"ל", "היה", "לך", "לפרוע", "את", "שלך", "כשמכרת", "לי", "את", "השדה"]

def words : List String := paragraph1 ++ paragraph2
abbrev claimValid3206 (paidFirst : Bool) : Bool := paidFirst

theorem textualCase  :
    ((words.drop 12).take 5 = ["אדמון", "אומר", "יכול", "הוא", "שיאמר"]) ∧
    (claimValid3206 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 48).take 9 = ["באתרא", "דיהבי", "זוזי", "והדר", "כתבי", "שטרא", "כ\"ע", "לא", "פליגי"]) ∧
    (claimValid3206 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdmonAndTheBillOfSale
