import VerifiedTalmud.Catalog
/-! 140b:2. Track what the adjective tereifa modifies in the objection and Abaye’s answer. This concerns the description, not an exhaustive rule of liability. -/
namespace Talmud.MotherBirdModifier
open Catalog

def words : List String := ["והתניא", "אם", "אפרוחין", "טרפה", "חייב", "בשילוח", "אמר", "אביי", "הכי", "קאמר", "אפרוח", "שאמן", "טרפה", "חייב", "בשילוח"]

def named (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 2 = ["אמר", "אביי"]) else
  false
def describes (onMother mother chicks : Bool) := if onMother then mother else chicks

theorem readings (m c : Bool) :
    named «abaye» = true ∧
    (words.drop 1).take 3 = ["אם", "אפרוחין", "טרפה"] ∧
    (words.drop 10).take 3 = ["אפרוח", "שאמן", "טרפה"] ∧
    (describes true m c ≠ describes false m c ↔ m ≠ c) := by
  cases m <;> cases c <;> decide

theorem resolution :
    named «abaye» = true ∧
    (words.drop 11).take 4 = ["שאמן", "טרפה", "חייב", "בשילוח"] ∧
    (describes true true false = true ∧ describes false true false = false) := by
  decide

end Talmud.MotherBirdModifier
