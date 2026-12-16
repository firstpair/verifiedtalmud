import VerifiedTalmud.Catalog
/-! 58b:6. The first coordinate tracks permission to go out wearing the bell. The second tracks susceptibility to impurity, held common to both. Assume the objection’s premise provisionally. Neither location then yields the susceptibility asserted for both. -/
namespace Talmud.TwoBellLocationsAndTheCommonObjection
open Catalog

def words : List String := ["במאי", "אוקימתא", "בדלית", "ליה", "עינבל", "אימא", "מציעתא", "ולא", "בזוג", "שבצוארו", "אבל", "יוצא", "הוא", "בזוג", "שבכסותו", "וזה", "וזה", "מקבלין", "טומאה", "אי", "דלית", "ליה", "עינבל", "מי", "מקבלי", "טומאה"]

abbrev allowed112 (garment : Bool) := garment
abbrev fits112 (garment susceptible : Bool) := (allowed112 garment, susceptible)

theorem textualCase (s : Bool) :
    ((words.drop 7).take 8 = ["ולא", "בזוג", "שבצוארו", "אבל", "יוצא", "הוא", "בזוג", "שבכסותו"] ∧
     (words.drop 15).take 4 = ["וזה", "וזה", "מקבלין", "טומאה"]) ∧
    ((fits112 true s).1 ≠ (fits112 false s).1 ∧ (fits112 true s).2 = (fits112 false s).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    ((words.drop 15).take 4 = ["וזה", "וזה", "מקבלין", "טומאה"] ∧
     (words.drop 19).take 7 = ["אי", "דלית", "ליה", "עינבל", "מי", "מקבלי", "טומאה"]) ∧
    ((fits112 g false).2 ≠ (fits112 g true).2) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwoBellLocationsAndTheCommonObjection
