import VerifiedTalmud.Catalog
/-! 56b:3–4. Assume two shoes, one already on. The flag marks good tidings. The second verse supplies the remedy by the opposite effect. -/
namespace Talmud.OneShoeOn
open Catalog

def paragraph3 : List String := ["אדהכי", "אתי", "פריסתקא", "עליה", "מרומי", "אמר", "ליה", "קום", "דמית", "ליה", "קיסר", "ואמרי", "הנהו", "חשיבי", "דרומי", "לאותיבך", "ברישא", "הוה", "סיים", "חד", "מסאני", "בעא", "למסיימא", "לאחרינא", "לא", "עייל", "בעא", "למשלפא", "לאידך", "לא", "נפק", "אמר", "מאי", "האי"]
def paragraph4 : List String := ["אמר", "ליה", "לא", "תצטער", "שמועה", "טובה", "אתיא", "לך", "דכתיב", "(משלי", "טו,", "ל)", "שמועה", "טובה", "תדשן", "עצם", "אלא", "מאי", "תקנתיה", "ליתי", "איניש", "דלא", "מיתבא", "דעתך", "מיניה", "ולחליף", "קמך", "דכתיב", "(משלי", "יז,", "כב)", "ורוח", "נכאה", "תיבש", "גרם", "עבד", "הכי", "עייל", "אמר", "ליה", "ומאחר", "דחכמיתו", "כולי", "האי", "עד", "האידנא", "אמאי", "לא", "אתיתו", "לגבאי", "אמר", "ליה", "ולא", "אמרי", "לך", "אמר", "ליה", "אנא", "נמי", "אמרי", "לך"]

def words : List String := paragraph3 ++ paragraph4
abbrev swells (goodNews : Bool) := goodNews

theorem textualCase (s w : Nat) :
    ((words.drop 18).take 8 = ["סיים", "חד", "מסאני", "בעא", "למסיימא", "לאחרינא", "לא", "עייל"]) ∧
    (s = 2 → w = 1 → s - w = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    ((words.drop 46).take 4 = ["שמועה", "טובה", "תדשן", "עצם"] ∧
     (words.drop 65).take 4 = ["ורוח", "נכאה", "תיבש", "גרם"]) ∧
    (swells a ≠ swells b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OneShoeOn
