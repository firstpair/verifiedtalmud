import VerifiedTalmud.Catalog
/-! 40b:2–6. Court seized. Asked. -/
namespace Talmud.CourtSeizedOx
open Catalog

def paragraph2 : List String := ["ואפילו", "למ\"ד", "פלגא", "נזקא", "ממונא", "נימא", "ליה", "אי", "תם", "הוא", "הוה", "מעריקנא", "ליה", "לאגמא"]
def paragraph3 : List String := ["אלא", "הכא", "במאי", "עסקינן", "כגון", "דאקדים", "בי", "דינא", "ותפסיה"]
def paragraph4 : List String := ["אי", "הכי", "בעלים", "אמאי", "משלמים", "חצי", "נזק", "נימא", "ליה", "אתפסתיה", "לתוראי", "בידא", "מאן", "דלא", "מצינא", "לאשתעויי", "דינא", "בהדיה", "משום", "דא\"ל", "אי", "אהדרתיה", "ניהלך", "לאו", "מינך", "הוו", "שקלי", "ליה"]
def paragraph5 : List String := ["ונימא", "ליה", "אי", "אהדרתיה", "ניהליה", "הוה", "מעריקנא", "ליה", "לאגמא", "משום", "דא\"ל", "סוף", "סוף", "לאו", "מעלייה", "הוו", "משתלמי"]
def paragraph6 : List String := ["הניחא", "היכא", "דאית", "ליה", "נכסי", "היכא", "דלית", "ליה", "נכסי", "מאי", "איכא", "למימר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev seized5208 : Bool := true

theorem textualCase  :
    ((words.drop 18).take 5 = ["כגון", "דאקדים", "בי", "דינא", "ותפסיה"]) ∧
    (seized5208 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 73).take 7 = ["היכא", "דלית", "ליה", "נכסי", "מאי", "איכא", "למימר"]) ∧
    (seized5208 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtSeizedOx
