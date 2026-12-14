import VerifiedTalmud.Catalog

namespace Talmud.DeniedDebtAnswer
open Catalog
set_option autoImplicit false

def answers (p : Person) (a i d : Prop) := p=«shmuel-(amora)» ∧ ((a → ¬i) ∧ (i ∨ d))

theorem need (a i d : Prop) (h : answers «shmuel-(amora)» a i d) (k : a) : d ∧ ¬i := by
  unfold answers at *
  grind

theorem admission (a i : Prop) : answers «shmuel-(amora)» a i False ↔ ¬a ∧ i := by
  unfold answers at *
  grind

end Talmud.DeniedDebtAnswer
