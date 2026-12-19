import VerifiedTalmud.Catalog
/-! 103a:14–15. Disputed. Treifa on limb. -/
namespace Talmud.LimbProhibitionOnFat
open Catalog

def paragraph14 : List String := ["ואי", "בעית", "אימא", "דכ\"ע", "בהמה", "בחייה", "לאו", "לאברים", "עומדת", "ובמיתי", "איסור", "אבר", "וחייל", "אאיסור", "חלב", "ואאיסור", "טרפה", "קא", "מיפלגי", "מר", "סבר", "אתי", "חייל", "ומר", "סבר", "לא", "אתי", "חייל"]
def paragraph15 : List String := ["ואי", "בעית", "אימא", "דכולי", "עלמא", "בהמה", "בחייה", "לאברים", "עומדת", "וכגון", "שנטרפה", "לאחר", "מכאן", "ובמיתי", "איסור", "טרפה", "מיחל", "אאיסור", "אבר", "קא", "מיפלגי"]

def words : List String := paragraph14 ++ paragraph15
abbrev disputed4106 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 5 = ["איסור", "אבר", "וחייל", "אאיסור", "חלב"]) ∧
    (disputed4106 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 7 = ["איסור", "טרפה", "מיחל", "אאיסור", "אבר", "קא", "מיפלגי"]) ∧
    (disputed4106 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbProhibitionOnFat
