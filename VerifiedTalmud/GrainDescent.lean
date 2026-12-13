import VerifiedTalmud.Catalog

namespace Talmud.GrainDescent
open Catalog
set_option autoImplicit false

def kinds (p : Person) (w z b : Nat) := p=«rabbi-yonah» ∧ (w=z ∧ z≠b)

theorem infer (w z b : Nat) (x : kinds «rabbi-yonah» w z b) : w≠b ∧ kinds «rabbi-yonah» z w b := by
  unfold kinds at *
  grind

theorem test (w z b t : Nat) (x : kinds «rabbi-yonah» w z b) : (kinds «rabbi-yonah» w z t ↔ kinds «rabbi-yonah» z w t) ∧ (w=t ↔ z=t) := by
  unfold kinds at *
  grind

end Talmud.GrainDescent
