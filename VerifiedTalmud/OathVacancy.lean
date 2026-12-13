import VerifiedTalmud.Catalog
/-! 27b:14–15. Two successive oaths of identical scope. A valid dissolution removes an oath from consideration. -/
namespace Talmud.OathVacancy
open Catalog

def effective (p : Person) (first second : Bool) : Option Nat :=
  if first then some 1 else if p = «rava» ∧ second then some 2 else none
theorem dormant : effective «rava» true true = effective «rava» true false ∧
    effective «rava» false true ≠ effective «rava» false false := by decide
theorem absorption (a b : Bool) : effective «rava» a b = none ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide
theorem replacement (b : Bool) : effective «rava» false b = some 2 ↔ b = true := by cases b <;> decide

end Talmud.OathVacancy
