import VerifiedTalmud.Catalog
/-! 106b:3. DISTINCTION Within the stated case of a false theft claim, compare the basic payment with slaughter and sale. -/
namespace Talmud.FalseTheftDeposit
open Catalog

inductive Act where | claim | slaughter | sale deriving DecidableEq
def factor (p : Person) (a : Act) (ox : Bool) : Nat :=
  if p ≠ «rabbi-yochanan-b-napacha» then 0 else if a = .claim then 2 else if ox then 5 else 4

theorem species (a : Act) :
    factor «rabbi-yochanan-b-napacha» a true = factor «rabbi-yochanan-b-napacha» a false ↔ a = .claim := by cases a <;> decide

theorem identify (a : Act) (ox : Bool) :
    (factor «rabbi-yochanan-b-napacha» a ox > 2) ↔ a = .slaughter ∨ a = .sale := by cases a <;> cases ox <;> decide

end Talmud.FalseTheftDeposit
