import VerifiedTalmud.Catalog
/-! 8a:12–13. Track only the fate of the caravan’s property in this case. Days are completed days and the threshold is specific to this comparison. Hold the other facts of the caravan case fixed. This is not the general municipal membership test. -/
namespace Talmud.AStayOfThirtyDaysAndTheCaravan
open Catalog

def paragraph12 : List String := ["וכמה", "יהא", "בעיר", "ויהא", "כאנשי", "העיר", "וכו':", "ורמינהי", "החמרת", "והגמלת", "העוברת", "ממקום", "למקום", "ולנה", "בתוכה", "והודחה", "עמהן", "הן", "בסקילה", "וממונן", "פלט"]
def paragraph13 : List String := ["ואם", "נשתהו", "שם", "שלשים", "יום", "הן", "בסייף", "וממונן", "אבד"]

def words : List String := paragraph12 ++ paragraph13
abbrev loses73 (days : Nat) := 30 ≤ days

theorem textualCase (n : Nat) :
    ((words.drop 8).take 9 = ["החמרת", "והגמלת", "העוברת", "ממקום", "למקום", "ולנה", "בתוכה", "והודחה", "עמהן"] ∧
     (words.drop 19).take 2 = ["וממונן", "פלט"] ∧
     (words.drop 21).take 5 = ["ואם", "נשתהו", "שם", "שלשים", "יום"] ∧
     (words.drop 28).take 2 = ["וממונן", "אבד"]) ∧
    ((¬ loses73 n ∧ loses73 (n+1)) ↔ n = 29) := by
  refine ⟨by decide, ?_⟩
  unfold loses73
  omega

theorem consequence (n m : Nat) :
    ((words.drop 21).take 5 = ["ואם", "נשתהו", "שם", "שלשים", "יום"] ∧
     (words.drop 28).take 2 = ["וממונן", "אבד"]) ∧
    (loses73 n → n ≤ m → loses73 m) := by
  refine ⟨by decide, ?_⟩
  unfold loses73
  omega

end Talmud.AStayOfThirtyDaysAndTheCaravan
