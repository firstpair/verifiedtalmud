import VerifiedTalmud.Catalog
/-! 8b:12–13. Model a storage area into which leaven is never taken as requiring zero rows. Leave the count unspecified for a bread-accessible cellar outside the meal supply case. The reconstructed clause concerns a cellar into which leaven comes and from which wine is supplied during the meal. -/
namespace Talmud.TheCellarThatSuppliesTheMeal
open Catalog

def paragraph12 : List String := ["ובמה", "אמרו", "ב'", "שורות", "וכו':", "מרתף", "מאן", "דכר", "שמיה"]
def paragraph13 : List String := ["הכי", "קאמר", "כל", "מקום", "שאין", "מכניסין", "בו", "חמץ", "אין", "צריך", "בדיקה", "ואוצרות", "יין", "ואוצרות", "שמן", "נמי", "אין", "צריך", "בדיקה", "ובמה", "אמרו", "שתי", "שורות", "במרתף", "מקום", "שמכניסין", "בו", "חמץ", "ובמסתפק:"]

def words : List String := paragraph12 ++ paragraph13
abbrev rows1496 (bread supply : Bool) : Option Nat := if !bread then some 0 else if supply then some 2 else none

theorem textualCase (b s : Bool) :
    ((words.drop 5).take 4 = ["מרתף", "מאן", "דכר", "שמיה"] ∧
     (words.drop 11).take 17 = ["כל", "מקום", "שאין", "מכניסין", "בו", "חמץ", "אין", "צריך", "בדיקה", "ואוצרות", "יין", "ואוצרות", "שמן", "נמי", "אין", "צריך", "בדיקה"]) ∧
    (rows1496 b s = some 0 ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (b s : Bool) :
    ((words.drop 28).take 10 = ["ובמה", "אמרו", "שתי", "שורות", "במרתף", "מקום", "שמכניסין", "בו", "חמץ", "ובמסתפק:"]) ∧
    (rows1496 b s = some 2 ↔ b = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.TheCellarThatSuppliesTheMeal
