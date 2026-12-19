import VerifiedTalmud.Catalog
/-! 87a:1–2. The flag says whether the price rises for credit. Pay for waiting. -/
namespace Talmud.WaitingForPayment
open Catalog

def paragraph1 : List String := ["ולגורן", "יפה", "סלע", "אסור", "להנות", "הימנו", "אבל", "אם", "שכרו", "מהיום", "בדינר", "ליום", "ולגורן", "יפה", "סלע", "מותר"]
def paragraph2 : List String := ["ואי", "ס\"ד", "כור", "בשלשים", "סאה", "בסלע", "אני", "מוכר", "לך", "ראשון", "ראשון", "קנה", "ה\"נ", "קמא", "קמא", "מיפסק", "פסק", "ואסור", "להנות", "הימנו", "מדינר", "ליום", "ולגורן", "יפה", "סלע", "מותר", "אמאי", "והא", "אגר", "נטר", "לי", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden3857 (higherForCredit : Bool) : Bool := higherForCredit

theorem textualCase  :
    ((words.drop 0).take 6 = ["ולגורן", "יפה", "סלע", "אסור", "להנות", "הימנו"]) ∧
    (forbidden3857 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 5 = ["והא", "אגר", "נטר", "לי", "הוא"]) ∧
    (forbidden3857 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaitingForPayment
