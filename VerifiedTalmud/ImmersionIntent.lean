import VerifiedTalmud.Catalog

namespace Talmud.ImmersionIntent
open Catalog
set_option autoImplicit false

def freedom (p : Person) (b e : Prop) := p=«rava» ∧ (b ∨ e)

theorem order (b e : Prop) : (freedom «rava» b e ∧ ¬freedom «rava» (¬b) e) ↔ b ∧ ¬e := by
  unfold freedom at *
  grind

theorem intent (b e : Prop) : (¬freedom «rava» b e ∧ freedom «rava» b True) ↔ ¬b ∧ ¬e := by
  unfold freedom at *
  grind

end Talmud.ImmersionIntent
