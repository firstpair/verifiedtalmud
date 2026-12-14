import VerifiedTalmud.Catalog
/-! 10a:25. Count the five comparisons in the paragraph. Seeing without being seen is the second of the five. -/
namespace Talmud.FiveLikenesses
open Catalog

def words : List String := ["מה", "הקב\"ה", "מלא", "כל", "העולם", "אף", "נשמה", "מלאה", "את", "כל", "הגוף", "מה", "הקדוש", "ברוך", "הוא", "רואה", "ואינו", "נראה", "אף", "נשמה", "רואה", "ואינה", "נראית", "מה", "הקב\"ה", "זן", "את", "כל", "העולם", "כלו", "אף", "נשמה", "זנה", "את", "כל", "הגוף", "מה", "הקב\"ה", "טהור", "אף", "נשמה", "טהורה", "מה", "הקב\"ה", "יושב", "בחדרי", "חדרים", "אף", "נשמה", "יושבת", "בחדרי", "חדרים", "יבא", "מי", "שיש", "בו", "חמשה", "דברים", "הללו", "וישבח", "למי", "שיש", "בו", "חמשה", "דברים", "הללו:"]

theorem textualCase (a b : Nat) :
    ((words.drop 52).take 14 = ["יבא", "מי", "שיש", "בו", "חמשה", "דברים", "הללו", "וישבח", "למי", "שיש", "בו", "חמשה", "דברים", "הללו:"]) ∧
    (a = 5 → b = 5 → a = b ∧ a + b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    ((words.drop 15).take 3 = ["רואה", "ואינו", "נראה"]) ∧
    (n = 5 → n - 2 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveLikenesses
