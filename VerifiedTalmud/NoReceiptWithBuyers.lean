import VerifiedTalmud.Catalog
/-! 169b:1–2. A receipt is written. No receipt. -/
namespace Talmud.NoReceiptWithBuyers
open Catalog

def paragraph1 : List String := ["אמר", "להו", "בעלמא", "כותבין", "שובר", "והכא", "היינו", "טעמא", "דדלמא", "אזיל", "בעל", "חוב", "וטריף", "מיניה", "דלוקח", "ואזיל", "איהו", "וטריף", "לקוחות", "ושובר", "גבי", "לקוחות", "ליכא"]
def paragraph2 : List String := ["סוף", "סוף", "לקוחות", "לאו", "אמרי", "דארעא", "הדרי"]

def words : List String := paragraph1 ++ paragraph2
abbrev receipt3967 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 3 = ["בעלמא", "כותבין", "שובר"]) ∧
    (receipt3967 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 4 = ["ושובר", "גבי", "לקוחות", "ליכא"]) ∧
    (receipt3967 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoReceiptWithBuyers
