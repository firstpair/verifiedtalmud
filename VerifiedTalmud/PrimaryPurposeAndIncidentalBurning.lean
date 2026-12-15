import VerifiedTalmud.Catalog
/-! 12b:12–13. Compare dough burned only upon impurity with the portion designated for fire from the outset. Track the distinction blocking the proposed analogy from Sabbatical dough. -/
namespace Talmud.PrimaryPurposeAndIncidentalBurning
open Catalog

def paragraph12 : List String := ["תנ\"ה", "מנין", "לאוכל", "מעיסת", "שביעית", "עד", "שלא", "הורמה", "חלתה", "שחייב", "מיתה", "שנאמר", "לדורותיכם"]
def paragraph13 : List String := ["ולגמר", "מינה", "התם", "עיקר", "לאכילה", "הכא", "עיקר", "לשריפה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev burns (primaryFire impure : Bool) := primaryFire || impure
abbrev distinction (primaryFire : Bool) := primaryFire

theorem textualCase (i : Bool) :
    ((words.drop 15).take 6 = ["התם", "עיקר", "לאכילה", "הכא", "עיקר", "לשריפה:"]) ∧
    (burns false i = burns true i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p i : Bool) :
    ((words.drop 1).take 10 = ["מנין", "לאוכל", "מעיסת", "שביעית", "עד", "שלא", "הורמה", "חלתה", "שחייב", "מיתה"] ∧
     (words.drop 13).take 5 = ["ולגמר", "מינה", "התם", "עיקר", "לאכילה"]) ∧
    (burns p i ≠ distinction p ↔ p = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.PrimaryPurposeAndIncidentalBurning
