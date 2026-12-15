import VerifiedTalmud.Catalog
/-! 99a:5–6. Quantities are in se’a: a half-kor (letekh) is 15 and a kor 30. The agent who sold more than he was told added to the owner’s words, so the half-kor he was asked to sell stands. Quantities are in se’a (kor 30, half-kor 15). Only the case where the agent sold less than he was told is raised as a dilemma; selling more is settled. -/
namespace Talmud.AgentSoldMoreOrLessThanTold
open Catalog

def paragraph5 : List String := ["ואיכא", "דאמרי", "הא", "לא", "תיבעי", "לך", "היכא", "דאמר", "ליה", "זיל", "זבין", "לי", "ליתכא", "וזבין", "ליה", "כורא", "דודאי", "מוסיף", "על", "דבריו", "הוי"]
def paragraph6 : List String := ["כי", "תיבעי", "לך", "דאמר", "ליה", "זיל", "זבין", "לי", "כורא", "ואזיל", "וזבין", "ליה", "ליתכא", "מאי", "מי", "אמרינן", "א\"ל", "דטבא", "לך", "עבדי", "לך", "דאי", "לא", "מצטרכי", "לך", "זוזי", "לא", "מצית", "הדרת", "ביה"]

def words : List String := paragraph5 ++ paragraph6
abbrev validPart (asked sold : Nat) : Nat := min asked sold
abbrev isDilemma (asked sold : Nat) : Bool := decide (sold < asked)

theorem textualCase  :
    ((words.drop 9).take 7 = ["זיל", "זבין", "לי", "ליתכא", "וזבין", "ליה", "כורא"]) ∧
    (validPart 15 30 = 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 9 = ["זיל", "זבין", "לי", "כורא", "ואזיל", "וזבין", "ליה", "ליתכא", "מאי"]) ∧
    (isDilemma 30 15 = true ∧ isDilemma 15 30 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentSoldMoreOrLessThanTold
