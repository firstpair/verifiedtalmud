import VerifiedTalmud.Catalog
/-! 3a:14–15. Distinguish becoming aware of a sensation from identifying it correctly. Grant that discomfort wakes the sleeper. A mistaken identification can still prevent recognition, regardless of prior wakefulness. Changing whether discomfort awakens the person affects recognition if and only if she had been asleep and the sensation would be correctly identified. -/
namespace Talmud.HillelAndTheMisreadSensation
open Catalog

def paragraph14 : List String := ["ואב\"א", "היינו", "טעמא", "דשמאי", "הואיל", "ואשה", "מרגשת", "בעצמה", "והלל", "כסבורה", "הרגשת", "מי", "רגלים", "היא"]
def paragraph15 : List String := ["ולשמאי", "האיכא", "ישנה", "ישנה", "נמי", "אגב", "צערה", "מיתערא", "מידי", "דהוה", "אהרגשת", "מי", "רגלים"]

def words : List String := paragraph14 ++ paragraph15
def recognizes (awake stirred mistake : Bool) := (awake || stirred) && !mistake

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 8).take 1 = ["והלל"]) else
  if p = «shammai» then decide ((words.drop 3).take 1 = ["דשמאי"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 5).take 3 = ["ואשה", "מרגשת", "בעצמה"] ∧
     (words.drop 8).take 6 = ["והלל", "כסבורה", "הרגשת", "מי", "רגלים", "היא"] ∧
     (words.drop 19).take 3 = ["אגב", "צערה", "מיתערא"]) ∧
    (recognizes a true m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (a m : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 15).take 2 = ["האיכא", "ישנה"] ∧
     (words.drop 17).take 5 = ["ישנה", "נמי", "אגב", "צערה", "מיתערא"] ∧
     (words.drop 9).take 5 = ["כסבורה", "הרגשת", "מי", "רגלים", "היא"]) ∧
    (recognizes a false m ≠ recognizes a true m ↔ a = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.HillelAndTheMisreadSensation
