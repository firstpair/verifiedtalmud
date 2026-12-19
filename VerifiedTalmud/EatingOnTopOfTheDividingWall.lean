import VerifiedTalmud.Catalog
/-! 76b:12–13. For the specified ten-high, four-wide wall use zero for intact, positive cubits for an opening qualifying as a breach. The pair records permission to make two and permission to make one. Each group may ascend on its own side to eat. Taking fruit down defeats permission even if both groups have ascended. -/
namespace Talmud.EatingOnTopOfTheDividingWall
open Catalog

def paragraph12 : List String := ["מתני׳", "כותל", "שבין", "ב'", "חצירות", "גבוה", "עשרה", "ורוחב", "ארבעה", "מערבין", "שנים", "ואין", "מערבין", "אחד"]
def paragraph13 : List String := ["היו", "בראשו", "פירות", "אלו", "עולין", "מכאן", "ואוכלין", "ואלו", "עולין", "מכאן", "ואוכלין", "ובלבד", "שלא", "יורידו", "למטן"]

def words : List String := paragraph12 ++ paragraph13
def context76bp14 : List String := ["נפרצה", "הכותל", "עד", "עשר", "אמות", "מערבין", "שנים", "ואם", "רצו", "מערבין", "אחד", "מפני", "שהוא", "כפתח", "יותר", "מכאן", "מערבין", "אחד", "ואין", "מערבין", "שנים:"]
def options (breach : Nat) := (decide (breach ≤ 10), decide (0 < breach))
def useFruit (left ascendedLeft ascendedRight down : Bool) :=
  (if left then ascendedLeft else ascendedRight) && !down

theorem textualCase (n : Nat) :
    ((words.drop 1).take 13 = ["כותל", "שבין", "ב'", "חצירות", "גבוה", "עשרה", "ורוחב", "ארבעה", "מערבין", "שנים", "ואין", "מערבין", "אחד"]) ∧
    (((context76bp14.drop 0).take 21 = ["נפרצה", "הכותל", "עד", "עשר", "אמות", "מערבין", "שנים", "ואם", "רצו", "מערבין", "אחד", "מפני", "שהוא", "כפתח", "יותר", "מכאן", "מערבין", "אחד", "ואין", "מערבין", "שנים:"]) ∧ ((options n = (true,false) ↔ n = 0) ∧ (options n = (true,true) ↔ 0 < n ∧ n ≤ 10) ∧ (options n = (false,true) ↔ 10 < n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [options]
  omega

theorem consequence (left l r : Bool) :
    ((words.drop 17).take 12 = ["אלו", "עולין", "מכאן", "ואוכלין", "ואלו", "עולין", "מכאן", "ואוכלין", "ובלבד", "שלא", "יורידו", "למטן"]) ∧
    (useFruit left true true true = false ∧ (useFruit true l r false ≠ useFruit false l r false ↔ l ≠ r)) := by
  refine ⟨by decide, ?_⟩
  cases left <;> cases l <;> cases r <;> decide

end Talmud.EatingOnTopOfTheDividingWall
