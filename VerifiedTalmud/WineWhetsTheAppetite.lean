import VerifiedTalmud.Catalog
/-! 108a:1. The flag says whether it is between the third and fourth cups. Wine whets the appetite. -/
namespace Talmud.WineWhetsTheAppetite
open Catalog

def words : List String := ["בין", "הכוסות", "הללו", "אם", "רצה", "לשתות", "ישתה", "בין", "שלישי", "לרביעי", "לא", "ישתה", "ואי", "אמרת", "מסעד", "סעיד", "אמאי", "ישתה", "הא", "קא", "אכיל", "למצה", "אכילה", "גסה", "אלא", "שמע", "מינה", "מגרר", "גריר"]

abbrev drink2685 (betweenThirdFourth : Bool) : Bool := !betweenThirdFourth

theorem textualCase  :
    ((words.drop 0).take 12 = ["בין", "הכוסות", "הללו", "אם", "רצה", "לשתות", "ישתה", "בין", "שלישי", "לרביעי", "לא", "ישתה"]) ∧
    (drink2685 false = true ∧ drink2685 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["אלא", "שמע", "מינה", "מגרר", "גריר"]) ∧
    (drink2685 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineWhetsTheAppetite
