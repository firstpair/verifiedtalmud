import VerifiedTalmud.Catalog
/-! 120a:6–7. Concern. Married a priest. -/
namespace Talmud.PriestMarriedHere
open Catalog

def paragraph6 : List String := ["וליחוש", "דלמא", "בגיטא", "אתאי", "והאי", "דקאמרה", "הכי", "לקלקלא", "לצרה", "היא", "מיכוונה"]
def paragraph7 : List String := ["אי", "דאינסיב", "לישראל", "הכי", "נמי", "הכא", "במאי", "עסקי'", "דאינסיב", "לכהן:"]

def words : List String := paragraph6 ++ paragraph7
abbrev priest4145 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וליחוש", "דלמא", "בגיטא", "אתאי"]) ∧
    (priest4145 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["הכא", "במאי", "עסקי'", "דאינסיב", "לכהן:"]) ∧
    (priest4145 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestMarriedHere
