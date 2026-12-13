import VerifiedTalmud.Catalog

namespace Talmud.NonPriestCarry
open Catalog
set_option autoImplicit false

def objection (p : Person) (n c v : Prop) := p=«rav-sheshet» ∧ ((n ∧ c → ¬v))

theorem conflict (n c v : Prop) (x : objection «rav-sheshet» n c v) (y : c ∧ v) : ¬n := by
  unfold objection at *
  grind

theorem ambiguity (n c : Prop) : (objection «rav-sheshet» n c True ∧ objection «rav-sheshet» n c False) ↔ ¬n ∨ ¬c := by
  unfold objection at *
  grind

end Talmud.NonPriestCarry
