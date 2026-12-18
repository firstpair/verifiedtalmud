import VerifiedTalmud.Catalog
/-! 23a:4–6. Test the suggested inclusion of a prohibited relationship. Treat eligibility with the father or another man as sufficient for general capacity. The reply treats the converted status separately. Compare the current test with one that also counts later eligibility. -/
namespace Talmud.CapacityBeforeAChangeOfStatus
open Catalog

def paragraph4 : List String := ["אימא", "בין", "שאומר", "לו", "אביך", "קיים", "בין", "שאומר", "לו", "אביך", "הוצא", "ואמר", "רחמנא", "אחותך", "היא", "לרבות", "אחותו", "משפחה", "ועובדת", "כוכבים", "אמר", "קרא", "בת", "אשת", "אביך", "מי", "שיש", "לו", "אישות", "לאביך", "בה", "פרט", "לאחותו", "משפחה", "ועובדת", "כוכבים"]
def paragraph5 : List String := ["ומה", "ראית", "מסתברא", "חייבי", "כריתות", "הוה", "ליה", "לרבות", "שכן", "תפסי", "בהן", "קדושין", "לעלמא"]
def paragraph6 : List String := ["אדרבה", "שפחה", "ועובדת", "כוכבים", "הוה", "ליה", "לרבות", "דאי", "מגיירה", "לדידיה", "נמי", "תפסי", "בה", "קדושין", "לכי", "מגיירה", "גופא", "אחרינא", "היא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev broad1944 (current later : Bool) := current || later

theorem textualCase (f o : Bool) :
    ((words.drop 25).take 6 = ["מי", "שיש", "לו", "אישות", "לאביך", "בה"] ∧
     (words.drop 44).take 5 = ["שכן", "תפסי", "בהן", "קדושין", "לעלמא"]) ∧
    (broad1944 f o ≠ f ↔ f = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence (c l : Bool) :
    ((words.drop 56).take 7 = ["דאי", "מגיירה", "לדידיה", "נמי", "תפסי", "בה", "קדושין"] ∧
     (words.drop 63).take 5 = ["לכי", "מגיירה", "גופא", "אחרינא", "היא"]) ∧
    (broad1944 c l = true ∧ c = false ↔ c = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.CapacityBeforeAChangeOfStatus
