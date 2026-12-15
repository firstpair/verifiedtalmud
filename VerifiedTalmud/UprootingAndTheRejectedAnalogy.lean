import VerifiedTalmud.Catalog
/-! 64a:4–5. Assume temporary maintenance is involved and hold permission for uprooting fixed. Use the alternative attribution to test the inference alone. Leave the separate wine case open. -/
namespace Talmud.UprootingAndTheRejectedAnalogy
open Catalog

def paragraph4 : List String := ["ואילו", "למעוטי", "תיפלה", "שרי"]
def paragraph5 : List String := ["לא", "הא", "מני", "רבנן", "היא"]

def words : List String := paragraph4 ++ paragraph5
abbrev exceptionNeeded (maintenanceForbidden uprootingAllowed : Bool) := maintenanceForbidden && uprootingAllowed

theorem textualCase (m : Bool) :
    ((words.drop 0).take 4 = ["ואילו", "למעוטי", "תיפלה", "שרי"]) ∧
    (exceptionNeeded m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (u : Bool) :
    ((words.drop 4).take 5 = ["לא", "הא", "מני", "רבנן", "היא"]) ∧
    (exceptionNeeded false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UprootingAndTheRejectedAnalogy
