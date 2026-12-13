import VerifiedTalmud.Catalog

namespace Talmud.DedicatedLeaven
open Catalog
set_option autoImplicit false

def reconcile (p : Person) (e l : Prop) := p=«rebbi-abun-b-rebbi-hiyya» ∧ ((¬e ↔ l))

theorem agree (e l : Prop) (x : reconcile «rebbi-abun-b-rebbi-hiyya» e l) : ¬(e ∧ l) ∧ (e ∨ l) := by
  unfold reconcile at *
  grind

theorem separate (e l : Prop) : ¬reconcile «rebbi-abun-b-rebbi-hiyya» e l ↔ (e ↔ l) := by
  unfold reconcile at *
  grind

end Talmud.DedicatedLeaven
