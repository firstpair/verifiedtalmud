import VerifiedTalmud.Catalog
/-! 65b:1. The flag says whether the agent reached the city. Until Mata Meḥasya. -/
namespace Talmud.NotValidUntilMataMehasya
open Catalog

def words : List String := ["גיטא", "לא", "הוי", "עד", "דמטית", "למתא", "מחסיא:"]

abbrev valid3002 (arrived : Bool) : Bool := arrived

theorem textualCase  :
    ((words.drop 0).take 3 = ["גיטא", "לא", "הוי"]) ∧
    (valid3002 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["עד", "דמטית", "למתא", "מחסיא:"]) ∧
    (valid3002 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotValidUntilMataMehasya
