import VerifiedTalmud.Catalog
/-! 44a:3. The first flag marks one who betrothed a woman, the second a betrothal forbidden to him as a priest. One who betrothed a virgin or a widow returns, so where no priestly prohibition applies, returning follows the betrothal. The flags are as before. “And has not taken her” excludes a widow betrothed to a High Priest and similar forbidden betrothals: he does not return. -/
namespace Talmud.BetrothedWidowReturnsFromWar
open Catalog

def words : List String := ["(דברים", "כ,", "ז)", "מי", "האיש", "אשר", "ארש", "אשה", "כו", "ת\"ר", "אשר", "ארס", "אחד", "המארס", "את", "הבתולה", "ואחד", "המארס", "את", "האלמנה", "ואחד", "שומרת", "יבם", "ואפילו", "חמשה", "אחין", "ומת", "אחד", "מהם", "במלחמה", "כולן", "חוזרין", "(דברים", "כ,", "ז)", "לא", "לקח", "ולא", "לקחה", "פרט", "לאלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לממזר", "ולנתין"]

abbrev returnsFromWar (betrothed priestBarred : Bool) : Bool := betrothed && !priestBarred

theorem textualCase (b : Bool) :
    ((words.drop 12).take 8 = ["אחד", "המארס", "את", "הבתולה", "ואחד", "המארס", "את", "האלמנה"]) ∧
    (returnsFromWar b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 39).take 4 = ["פרט", "לאלמנה", "לכהן", "גדול"]) ∧
    (returnsFromWar b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BetrothedWidowReturnsFromWar
