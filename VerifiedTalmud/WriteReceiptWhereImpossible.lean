import VerifiedTalmud.Catalog
/-! 89b:7–8. Collects how. Write a receipt. -/
namespace Talmud.WriteReceiptWhereImpossible
open Catalog

def paragraph7 : List String := ["אלמנה", "מן", "האירוסין", "במאי", "גביא", "בעדי", "מיתה", "וליחוש", "דלמא", "גירשה", "ומפקא", "גיטא", "וגביא"]
def paragraph8 : List String := ["אלא", "במקום", "דלא", "אפשר", "כתבינן", "שובר", "דאי", "לא", "תימא", "הכי", "עדי", "מיתה", "גופייהו", "ניחוש", "דלמא", "מפקא", "עדי", "מיתה", "בהאי", "בי", "דינא", "וגביא", "והדר", "מפקא", "בבי", "דינא", "אחרינא", "וגביא", "אלא", "ודאי", "במקום", "דלא", "אפשר", "כתבינן", "שובר"]

def words : List String := paragraph7 ++ paragraph8
abbrev receipt4855 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלמנה", "מן", "האירוסין", "במאי", "גביא"]) ∧
    (receipt4855 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 7 = ["אלא", "ודאי", "במקום", "דלא", "אפשר", "כתבינן", "שובר"]) ∧
    (receipt4855 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WriteReceiptWhereImpossible
