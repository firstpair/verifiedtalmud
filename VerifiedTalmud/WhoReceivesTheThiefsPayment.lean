import VerifiedTalmud.Catalog
/-! 33b:8–9. Coordinates give bailee and owner receipts from the thief in units of the stolen value. Compare payment with swearing and declining payment for the same applicable multiplier and value. -/
namespace Talmud.WhoReceivesTheThiefsPayment
open Catalog

def paragraph8 : List String := ["נמצא", "הגנב", "משלם", "תשלומי", "כפל", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "למי", "משלם", "למי", "שהפקדון", "אצלו"]
def paragraph9 : List String := ["נשבע", "ולא", "רצה", "לשלם", "נמצא", "הגנב", "משלם", "תשלומי", "כפל", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "למי", "משלם", "לבעל", "הפקדון:"]

def words : List String := paragraph8 ++ paragraph9
abbrev award (paid : Bool) (multiple value : Nat) := if paid then (multiple * value, 0) else (0, multiple * value)

theorem textualCase  :
    ((words.drop 11).take 5 = ["למי", "משלם", "למי", "שהפקדון", "אצלו"]) ∧
    (award true 2 1 = (2,0) ∧ award true 4 1 = (4,0) ∧ award true 5 1 = (5,0)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m v : Nat) :
    ((words.drop 16).take 4 = ["נשבע", "ולא", "רצה", "לשלם"] ∧
     (words.drop 31).take 4 = ["למי", "משלם", "לבעל", "הפקדון:"]) ∧
    ((award false m v).2 = (award true m v).1 ∧ (award false m v).1 = 0) := by
  refine ⟨by decide, ?_⟩
  constructor <;> rfl

end Talmud.WhoReceivesTheThiefsPayment
