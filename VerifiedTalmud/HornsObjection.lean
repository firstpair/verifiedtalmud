import VerifiedTalmud.Catalog

namespace Talmud.HornsObjection
open Catalog
set_option autoImplicit false

def objection (p : Person) (i r e : Prop) := p=«rav-sheshet» ∧ ((i → e) ∧ (r → ¬e))

theorem separate (i r e : Prop) (h : objection «rav-sheshet» i r e) (k : r) : ¬i ∧ ¬e := by
  unfold objection at *
  grind

theorem reply (i r : Prop) : (objection «rav-sheshet» i r False ∧ r) ↔ ¬i ∧ r := by
  unfold objection at *
  grind

end Talmud.HornsObjection
