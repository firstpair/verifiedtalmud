import VerifiedTalmud.Catalog

namespace Talmud.LeviteReceipt
open Catalog
set_option autoImplicit false

def assignment (p : Person) (l e : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (¬l ∨ ¬e)

theorem before (l : Prop) : assignment «rabbi-elazar-b-azaryah» l False ∧ (assignment «rabbi-elazar-b-azaryah» l True ↔ ¬l) := by
  unfold assignment at *
  grind

theorem distinction (l : Prop) (x : ¬assignment «rabbi-elazar-b-azaryah» l True) : l ∧ assignment «rabbi-elazar-b-azaryah» l False := by
  unfold assignment at *
  grind

end Talmud.LeviteReceipt
