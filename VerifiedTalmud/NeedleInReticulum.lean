import VerifiedTalmud.Catalog
/-! 36a:5. Limit the comparison to the two cases Abaye cites for the needle in the thickness of the reticulum wall. -/
namespace Talmud.NeedleInReticulum
open Catalog

def words : List String := ["אמר", "אביי", "אף", "אנו", "נאמר", "הובלילא", "בי", "כסי", "בי", "כסי", "הובלילא", "למאי", "נפקא", "מינה", "למחט", "שנמצאת", "בעובי", "בית", "הכוסות", "דמצד", "אחד", "כשירה", "ומשני", "צדדים", "טריפה"]

def named (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false
def valid (bothSides : Bool) := !bothSides

theorem sides (a b : Bool) :
    named «abaye» = true ∧
    (words.drop 19).take 3 = ["דמצד", "אחד", "כשירה"] ∧
    (words.drop 22).take 3 = ["ומשני", "צדדים", "טריפה"] ∧
    (valid a ≠ valid b ↔ a ≠ b) := by
  cases a <;> cases b <;> decide

theorem boundary :
    named «abaye» = true ∧
    (words.drop 14).take 5 = ["למחט", "שנמצאת", "בעובי", "בית", "הכוסות"] ∧
    (valid false = true ∧ valid true = false) := by
  decide

end Talmud.NeedleInReticulum
