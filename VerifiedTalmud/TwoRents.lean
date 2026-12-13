import VerifiedTalmud.Catalog

namespace Talmud.TwoRents
open Catalog
set_option autoImplicit false

def qualified (p : Person) (n : Nat) (f : Prop) := p=«shmuel-(amora)» ∧ (n=2 ∧ f)

theorem accident (n : Nat) : (¬qualified «shmuel-(amora)» n True ↔ n≠2) ∧ ¬qualified «shmuel-(amora)» 2 False := by
  unfold qualified at *
  grind

theorem comparison (n : Nat) : (qualified «shmuel-(amora)» n True ∧ ¬qualified «shmuel-(amora)» n False) ↔ n=2 := by
  unfold qualified at *
  grind

end Talmud.TwoRents
