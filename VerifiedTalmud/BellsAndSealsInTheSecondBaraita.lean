import VerifiedTalmud.Catalog
/-! 58a:8–9. Use the rules of the cited baraita for the enslaved person. The objects are a bell and a seal. Extend the comparison to the animal. Treat susceptibility as independent of attachment within each class. -/
namespace Talmud.BellsAndSealsInTheSecondBaraita
open Catalog

def paragraph8 : List String := ["ורמינהו", "לא", "יצא", "העבד", "בחותם", "שבצוארו", "ולא", "בחותם", "שבכסותו", "זה", "וזה", "אין", "מקבלין", "טומאה", "ולא", "בזוג", "שבצוארו", "אבל", "יוצא", "הוא", "בזוג", "שבכסותו", "זה", "וזה", "מקבלין", "טומאה"]
def paragraph9 : List String := ["ולא", "תצא", "בהמה", "לא", "בחותם", "שבצוארה", "ולא", "בחותם", "שבכסותה", "ולא", "בזוג", "שבכסותה", "ולא", "בזוג", "שבצוארה", "זה", "וזה", "אין", "מקבלין", "טומאה"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitted (human bell garment : Bool) := human && bell && garment
abbrev susceptible (human bell : Bool) := human && bell

theorem textualCase (b : Bool) :
    ((words.drop 1).take 8 = ["לא", "יצא", "העבד", "בחותם", "שבצוארו", "ולא", "בחותם", "שבכסותו"] ∧
     (words.drop 14).take 8 = ["ולא", "בזוג", "שבצוארו", "אבל", "יוצא", "הוא", "בזוג", "שבכסותו"]) ∧
    (permitted true b true ≠ permitted true b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h b g : Bool) :
    ((words.drop 22).take 4 = ["זה", "וזה", "מקבלין", "טומאה"] ∧
     (words.drop 26).take 3 = ["ולא", "תצא", "בהמה"] ∧
     (words.drop 41).take 5 = ["זה", "וזה", "אין", "מקבלין", "טומאה"]) ∧
    ((susceptible h b = true ∧ permitted h b g = false) ↔ h = true ∧ b = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> cases g <;> decide

end Talmud.BellsAndSealsInTheSecondBaraita
