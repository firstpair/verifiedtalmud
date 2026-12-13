import VerifiedTalmud.Catalog

namespace Talmud.CoinReliance
open Catalog
set_option autoImplicit false

def exposure (p : Person) (b r a : Prop) := p=«rabbi-shimon-b-lakish» ∧ b ∧ r ∧ a

theorem decisive (b r : Prop) : exposure «rabbi-shimon-b-lakish» b r True ∧ ¬exposure «rabbi-shimon-b-lakish» b r False ↔ b ∧ r := by
  unfold exposure at *
  grind

theorem missing (b r a : Prop) (x : a) : ¬exposure «rabbi-shimon-b-lakish» b r a ↔ ¬b ∨ ¬r := by
  unfold exposure at *
  grind

end Talmud.CoinReliance
