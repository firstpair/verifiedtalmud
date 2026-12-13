import VerifiedTalmud.Catalog

namespace Talmud.InitiationAnalogies
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a b : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((a ∧ ¬b) ∨ (¬a ∧ b))

theorem failure (a b : Prop) (x : transfer «rabbi-shimon-b-lakish» a b) : ¬(a ↔ b) ∧ (a ↔ ¬b) := by
  unfold transfer at *
  grind

theorem twoWays (a b : Prop) (x : transfer «rabbi-shimon-b-lakish» a b) : transfer «rabbi-shimon-b-lakish» b a ∧ ¬((a → b) ∧ (b → a)) := by
  unfold transfer at *
  grind

end Talmud.InitiationAnalogies
