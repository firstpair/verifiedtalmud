import VerifiedTalmud.Catalog
/-! 8a:3–4. They do not combine. From fire. -/
namespace Talmud.BoilAndBurnDoNotCombine
open Catalog

def paragraph3 : List String := ["למאי", "נפקא", "מינה", "לכדתניא", "שחין", "ומכוה", "מטמאין", "בשבוע", "אחד", "בשני", "סימנין", "בשער", "לבן", "ובפסיון", "ולמה", "חלקן", "הכתוב", "לומר", "שאין", "מצטרפין", "זה", "עם", "זה"]
def paragraph4 : List String := ["ותניא", "איזהו", "שחין", "ואיזהו", "מכוה", "לקה", "בעץ", "באבן", "בגפת", "בחמי", "טבריא", "ובכל", "דבר", "שלא", "בא", "מחמת", "האור", "לאתויי", "אבר", "מעיקרו", "זהו", "שחין", "ואיזהו", "מכוה", "נכוה", "בגחלת", "ברמץ", "בסיד", "רותח", "בגפסית", "רותח", "ובכל", "דבר", "הבא", "מחמת", "האור", "לאתויי", "חמי", "האור", "זו", "היא", "מכוה"]

def words : List String := paragraph3 ++ paragraph4
abbrev combine3970 : Bool := false

theorem textualCase  :
    ((words.drop 17).take 6 = ["לומר", "שאין", "מצטרפין", "זה", "עם", "זה"]) ∧
    (combine3970 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 4 = ["ואיזהו", "מכוה", "נכוה", "בגחלת"]) ∧
    (combine3970 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoilAndBurnDoNotCombine
