import VerifiedTalmud.Catalog

namespace Talmud.ConversionPair
open Catalog
set_option autoImplicit false

def positions (p : Person) (i b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬i ∧ b ∨ p=«rabbi-shimon-b-lakish» ∧ i ∧ ¬b

theorem inverse (p : Person) (i b : Prop) (x : positions p i b) : (i ↔ ¬b) ∧ (i ↔ p=«rabbi-shimon-b-lakish») := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold positions at *
  grind

theorem gap (i b : Prop) : ¬positions «rabbi-yochanan-b-napacha» i b ∧ ¬positions «rabbi-shimon-b-lakish» i b ↔ (i ↔ b) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold positions at *
  grind

end Talmud.ConversionPair
