import VerifiedTalmud.Catalog
/-! 3b:3. On Rabbi Elazar’s explanation the enumerated particulars limit lashes. Plowing is the example of a labor inferred but unlisted. Other conditions for punishment are held fixed. If the penalty followed prohibition alone, enumerating acts such as pruning would have no limiting effect. -/
namespace Talmud.TheFunctionOfTheListedLabors
open Catalog

def words : List String := ["דאם", "כן", "כל", "הני", "פרטי", "למה", "לי"]

abbrev lashes727 (prohibited listed : Bool) := prohibited && listed

theorem textualCase (p l : Bool) :
    ((words.drop 0).take 7 = ["דאם", "כן", "כל", "הני", "פרטי", "למה", "לי"]) ∧
    ((p = true ∧ lashes727 p l = false) ↔ p = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (p : Bool) :
    ((words.drop 2).take 5 = ["כל", "הני", "פרטי", "למה", "לי"]) ∧
    (lashes727 p true ≠ lashes727 p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheFunctionOfTheListedLabors
