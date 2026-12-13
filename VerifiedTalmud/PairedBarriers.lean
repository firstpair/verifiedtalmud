import VerifiedTalmud.Catalog

namespace Talmud.PairedBarriers
open Catalog
set_option autoImplicit false

def barrier (p : Person) (w k : Prop) := p=«rabbi-ila-jerusalem» ∧ (w ∨ k)

theorem omission (w k : Prop) : barrier «rabbi-ila-jerusalem» w k ∧ ¬w ↔ k ∧ ¬w := by
  unfold barrier at *
  grind

theorem needBoth (w k : Prop) : barrier «rabbi-ila-jerusalem» w k ∧ ¬(w ∧ k) ↔ ¬(w ↔ k) := by
  unfold barrier at *
  grind

end Talmud.PairedBarriers
