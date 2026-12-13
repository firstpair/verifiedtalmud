import VerifiedTalmud.Catalog

namespace Talmud.ReservedWood
open Catalog
set_option autoImplicit false

def wood (p : Person) (i s c : Prop) := p=«shmuel-(amora)» ∧ ((c ↔ ¬i ∨ s))

theorem exception (i s : Prop) : (wood «shmuel-(amora)» i s True ∧ ¬wood «shmuel-(amora)» i False True) ↔ i ∧ s := by
  unfold wood at *
  grind

theorem test (i s c : Prop) (x : wood «shmuel-(amora)» i s c) : (¬c ↔ i ∧ ¬s) ∧ (wood «shmuel-(amora)» (¬i) s c ↔ s) := by
  unfold wood at *
  grind

end Talmud.ReservedWood
