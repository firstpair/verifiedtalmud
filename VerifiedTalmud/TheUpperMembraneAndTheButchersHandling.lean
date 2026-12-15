import VerifiedTalmud.Catalog
/-! 9a:1. Model crumbling under handling as loss of integrity even when a membrane was originally present. Compare crumbling with preservation for a fixed initial state. The contrast requires a membrane to begin with. -/
namespace Talmud.TheUpperMembraneAndTheButchersHandling
open Catalog

def words : List String := ["מעילאי", "נמי", "קרמא", "איכא", "איידי", "דממשמשא", "ידא", "דטבחא", "מפתת"]

abbrev intact79 (present crumbles : Bool) := present && !crumbles

theorem textualCase (c : Bool) :
    ((words.drop 0).take 4 = ["מעילאי", "נמי", "קרמא", "איכא"] ∧
     (words.drop 4).take 5 = ["איידי", "דממשמשא", "ידא", "דטבחא", "מפתת"]) ∧
    (intact79 true c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    ((words.drop 0).take 4 = ["מעילאי", "נמי", "קרמא", "איכא"] ∧
     (words.drop 8).take 1 = ["מפתת"]) ∧
    (intact79 p true ≠ intact79 p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheUpperMembraneAndTheButchersHandling
