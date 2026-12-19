import VerifiedTalmud.Catalog
/-! 6a:6. The flag says whether deposited. Remove. -/
namespace Talmud.GentileLeavenDeposited
open Catalog

def words : List String := ["תנו", "רבנן", "נכרי", "שנכנס", "לחצירו", "של", "ישראל", "ובציקו", "בידו", "אין", "זקוק", "לבער", "הפקידו", "אצלו", "זקוק", "לבער", "יחד", "לו", "בית", "אין", "זקוק", "לבער", "שנא'", "לא", "ימצא"]

abbrev remove5053 (deposited : Bool) : Bool := deposited

theorem textualCase  :
    ((words.drop 2).take 10 = ["נכרי", "שנכנס", "לחצירו", "של", "ישראל", "ובציקו", "בידו", "אין", "זקוק", "לבער"]) ∧
    (remove5053 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["הפקידו", "אצלו", "זקוק", "לבער"]) ∧
    (remove5053 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileLeavenDeposited
