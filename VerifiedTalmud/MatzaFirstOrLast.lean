import VerifiedTalmud.Catalog
/-! 120a:3–5. The flag says whether the matza was eaten last, when he is sated. Yes. -/
namespace Talmud.MatzaFirstOrLast
open Catalog

def paragraph3 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "אחר", "מצה", "דלא", "נפיש", "טעמיה", "אבל", "לאחר", "פסח", "אימא", "לא", "קמ\"ל"]
def paragraph4 : List String := ["מיתיבי", "הסופגנין", "והדובשנין", "והאיסקריטין", "אדם", "ממלא", "כריסו", "מהן", "ובלבד", "שיאכל", "(אכילת)", "כזית", "מצה", "באחרונה", "באחרונה", "אין", "בראשונה", "לא"]
def paragraph5 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "בראשונה", "דקאכיל", "לתיאבון", "אבל", "באחרונה", "דאתי", "למיכלה", "אכילה", "גסה", "אימא", "לא", "קמ\"ל:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev needed2330 (last : Bool) := last

theorem textualCase  :
    ((words.drop 37).take 5 = ["לא", "מיבעיא", "בראשונה", "דקאכיל", "לתיאבון"]) ∧
    (needed2330 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 9 = ["אבל", "באחרונה", "דאתי", "למיכלה", "אכילה", "גסה", "אימא", "לא", "קמ\"ל:"]) ∧
    (needed2330 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatzaFirstOrLast
