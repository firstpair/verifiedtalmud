import VerifiedTalmud.Catalog
/-! 44b:4-7. Separate the role of the paternal recipient from the status of the daughter in this particular dispute. The example concerns an Israelite orphan. -/
namespace Talmud.OrphanFineContrast
open Catalog

def pays (p : Person) (hasFather israelite : Bool) :=
  if p = «rabbi-yose-b-chanina» then hasFather && israelite else p = «rava» && israelite


theorem contrast  :
    pays «rabbi-yose-b-chanina» false true = false ∧ pays «rava» false true = true := by decide

theorem premise (b : Bool) :
    pays «rabbi-yose-b-chanina» b true ≠ pays «rava» b true ↔ b = false := by cases b <;> decide

end Talmud.OrphanFineContrast
