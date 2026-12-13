import VerifiedTalmud.Catalog

namespace Talmud.JordanMovement
open Catalog
set_option autoImplicit false

def change (p : Person) (m e : Prop) := p=«rabbi-shimon-b-lakish» ∧ (m ∧ e)

theorem earth (m e : Prop) : (change «rabbi-shimon-b-lakish» m e ∧ ¬change «rabbi-shimon-b-lakish» m False) ↔ m ∧ e := by
  unfold change at *
  grind

theorem mismatch (m e : Prop) : (m ∧ ¬change «rabbi-shimon-b-lakish» m e) ↔ m ∧ ¬e := by
  unfold change at *
  grind

end Talmud.JordanMovement
