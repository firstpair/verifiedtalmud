import VerifiedTalmud.Catalog

namespace Talmud.DoorObjection
open Catalog
set_option autoImplicit false

def uniform (p : Person) (c d : Prop) := p=«rava» ∧ (c → d) ∧ (d → c)

theorem objection (c d : Prop) (a : c) (b : ¬d) : ¬uniform «rava» c d ∧ ¬uniform «rava» d c := by
  unfold uniform at *
  grind

theorem limits (c d : Prop) (x : uniform «rava» c d) : uniform «rava» (¬c) (¬d) ∧ ¬uniform «rava» c (¬d) := by
  unfold uniform at *
  by_cases c <;> grind

end Talmud.DoorObjection
