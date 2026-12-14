import VerifiedTalmud.Catalog
/-! 25b:8. Count the five definite guilt offerings and the single uncertain one that Ravina contrasts with them. A true flag marks a definite offering. The Mishnah quoted exempts only those liable to an uncertain guilt offering. -/
namespace Talmud.FiveDefiniteGuiltOfferings
open Catalog

def words : List String := ["רבינא", "אמר", "הכי", "קתני", "חמשה", "אשמות", "אין", "אחר", "מכפר", "כפרתן", "דכי", "מתיידע", "ליה", "מייתי", "אשם", "תלוי", "אחר", "מכפר", "כפרתו", "דלכי", "מתיידע", "לא", "מייתי", "כדתנן", "חייבי", "חטאות", "ואשמות", "ודאין", "שעבר", "עליהן", "יה\"כ", "חייבין", "להביא", "אחר", "יה\"כ", "חייבי", "אשמות", "תלויין", "פטורין:"]

abbrev stillOwed (definite : Bool) := definite

theorem textualCase (d t : Nat) :
    ((words.drop 4).take 6 = ["חמשה", "אשמות", "אין", "אחר", "מכפר", "כפרתן"]) ∧
    (d = 5 → t = 1 → d + t = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    ((words.drop 35).take 4 = ["חייבי", "אשמות", "תלויין", "פטורין:"]) ∧
    (stillOwed d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FiveDefiniteGuiltOfferings
