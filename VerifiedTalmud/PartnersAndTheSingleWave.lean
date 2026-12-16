import VerifiedTalmud.Catalog
/-! 94a:4–5. In the proposed stack only one partner touches the offering directly per wave. Each partner would need a separate contact slot. The singular wording requires exactly one wave. Together with direct contact this allows only one acting partner, however many own the offering. -/
namespace Talmud.PartnersAndTheSingleWave
open Catalog

def paragraph4 : List String := ["ותתרבה", "תנופה", "בחוברין", "מקל", "וחומר", "ומה", "סמיכה", "שלא", "נתרבתה", "בשחוטין", "נתרבתה", "בחוברין", "תנופה", "שנתרבתה", "בשחוטין", "אינו", "דין", "שנתרבתה", "בחוברין"]
def paragraph5 : List String := ["משום", "דלא", "אפשר", "היכי", "ליעביד", "לינפו", "כולהו", "בהדי", "הדדי", "קא", "הויא", "חציצה", "ליניף", "וליהדר", "וליניף", "תנופה", "אמר", "רחמנא", "ולא", "תנופות"]

def words : List String := paragraph4 ++ paragraph5
abbrev feasible132 (partners waves : Nat) := partners ≤ waves ∧ waves = 1

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["ותתרבה", "תנופה", "בחוברין", "מקל", "וחומר"] ∧
     (words.drop 24).take 7 = ["לינפו", "כולהו", "בהדי", "הדדי", "קא", "הויא", "חציצה"]) ∧
    (2 ≤ n → ¬ feasible132 n 1) := by
  refine ⟨by decide, ?_⟩
  unfold feasible132; omega

theorem consequence (n w : Nat) :
    ((words.drop 31).take 3 = ["ליניף", "וליהדר", "וליניף"] ∧
     (words.drop 34).take 5 = ["תנופה", "אמר", "רחמנא", "ולא", "תנופות"]) ∧
    (0 < n → (feasible132 n w ↔ n = 1 ∧ w = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold feasible132; omega

end Talmud.PartnersAndTheSingleWave
