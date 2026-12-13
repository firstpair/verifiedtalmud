import VerifiedTalmud.Catalog

namespace Talmud.TiedSheaves
open Catalog
set_option autoImplicit false

def retained (p : Person) (u t : Prop) := p=«rabbi-shimon-b-lakish» ∧ (u ∨ t)

theorem pitchfork (u t : Prop) : (retained «rabbi-shimon-b-lakish» u t ∧ ¬ retained «rabbi-shimon-b-lakish» u False) ↔ ¬u ∧ t := by
  unfold retained at *
  grind

theorem agreement (u t : Prop) : (retained «rabbi-shimon-b-lakish» u t ↔ retained «rabbi-shimon-b-lakish» True t) ↔ u ∨ t := by
  unfold retained at *
  grind

end Talmud.TiedSheaves
