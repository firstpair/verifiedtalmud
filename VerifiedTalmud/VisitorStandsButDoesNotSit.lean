import VerifiedTalmud.Catalog
/-! 39b:1. Flags: the visitor’s property is forbidden to the ill man, the visitor sits. The visitor’s property is forbidden to the ill man; where it is not, sitting would be allowed. -/
namespace Talmud.VisitorStandsButDoesNotSit
open Catalog

def words : List String := ["מתניתין", "קשיתיה", "מאי", "איריא", "דתני", "עומד", "אבל", "לא", "יושב", "שמע", "מינה", "דנכסי", "מבקר", "אסורין", "על", "החולה"]

abbrev mayStand (forbiddenToIll sitting : Bool) : Bool := !sitting || !forbiddenToIll

theorem textualCase  :
    ((words.drop 2).take 7 = ["מאי", "איריא", "דתני", "עומד", "אבל", "לא", "יושב"]) ∧
    (mayStand true false = true ∧ mayStand true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 11).take 5 = ["דנכסי", "מבקר", "אסורין", "על", "החולה"]) ∧
    (mayStand a true = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.VisitorStandsButDoesNotSit
