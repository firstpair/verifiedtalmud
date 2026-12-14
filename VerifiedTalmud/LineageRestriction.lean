import VerifiedTalmud.Catalog

namespace Talmud.LineageRestriction
open Catalog
set_option autoImplicit false

def barred (u z : Prop) := (u ∧ z)

theorem scope (u z : Prop) : (u ∧ ¬barred u z) ↔ u ∧ ¬z := by
  unfold barred at *
  grind

theorem transition (u z w : Prop) (x : ¬(barred u z ↔ barred u w)) : u ∧ ¬(z ↔ w) ∧ ¬barred False z := by
  unfold barred at *
  grind

end Talmud.LineageRestriction
