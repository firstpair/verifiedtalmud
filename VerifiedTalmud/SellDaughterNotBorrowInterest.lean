import VerifiedTalmud.Catalog
/-! 20a:20. Sells daughter. Sell rather than borrow. -/
namespace Talmud.SellDaughterNotBorrowInterest
open Catalog

def words : List String := ["לא", "באת", "לידו", "עד", "שמוכר", "את", "בתו", "שנאמר", "(שמות", "כא,", "ז)", "וכי", "ימכור", "איש", "את", "בתו", "לאמה", "ואע\"ג", "דבתו", "לא", "כתיבא", "בהאי", "ענינא", "הא", "קמ\"ל", "ניזבין", "אינש", "ברתיה", "ולא", "ניזיף", "בריביתא", "מאי", "טעמא", "ברתיה", "מגרעא", "ונפקא", "והא", "מוספא", "ואזלא"]

abbrev sell4732 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["לא", "באת", "לידו", "עד", "שמוכר", "את", "בתו"]) ∧
    (sell4732 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["ניזבין", "אינש", "ברתיה", "ולא", "ניזיף", "בריביתא"]) ∧
    (sell4732 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellDaughterNotBorrowInterest
