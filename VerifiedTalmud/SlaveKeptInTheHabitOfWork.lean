import VerifiedTalmud.Catalog
/-! 97a:3–4. The first flag marks a house kept inhabited, the second a slave kept in the habit of work. An inhabited house stays habitable. He is pleased that his slave does not lose his working habits. -/
namespace Talmud.SlaveKeptInTheHabitOfWork
open Catalog

def paragraph3 : List String := ["הכי", "השתא", "בשלמא", "התם", "בין", "למ\"ד", "ביתא", "מיתבא", "יתיב", "ניחא", "ליה", "בין", "למ\"ד", "(ישעיהו", "כד,", "יב)", "ושאיה", "יוכת", "שער", "ניחא", "ליה"]
def paragraph4 : List String := ["אלא", "הכא", "מי", "ניחא", "ליה", "דנכחוש", "עבדיה", "אמרי", "ה\"נ", "ניחא", "ליה", "דלא", "ליסתרי", "עבדיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev ownerPleased (houseInhabited slaveKeepsHabit : Bool) : Bool := houseInhabited || slaveKeepsHabit

theorem textualCase (s : Bool) :
    ((words.drop 6).take 3 = ["ביתא", "מיתבא", "יתיב"]) ∧
    (ownerPleased true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    ((words.drop 30).take 5 = ["ניחא", "ליה", "דלא", "ליסתרי", "עבדיה"]) ∧
    (ownerPleased h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SlaveKeptInTheHabitOfWork
