import VerifiedTalmud.Catalog

namespace Talmud.SeedUse
open Catalog
set_option autoImplicit false

def seed (p : Person) (s m y : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((m ↔ s) ∧ y)

theorem contrast (s m y : Prop) (x : seed «rabbi-yochanan-b-napacha» s m y) : (¬(m ↔ y) ↔ ¬s) ∧ (m → y) := by
  unfold seed at *
  grind

theorem change (s m y : Prop) (x : seed «rabbi-yochanan-b-napacha» s m y) : seed «rabbi-yochanan-b-napacha» (¬s) (¬m) y ∧ ¬seed «rabbi-yochanan-b-napacha» (¬s) m (¬y) := by
  unfold seed at *
  grind

end Talmud.SeedUse
