import VerifiedTalmud.Catalog

namespace Talmud.ResidualOwnership
open Catalog
set_option autoImplicit false

def correction (p : Person) (b c s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (b ∧ (b ↔ c) ∧ ¬(b ∧ s))

theorem consequence (b c s : Prop) (x : correction «rabbi-yochanan-b-napacha» b c s) : c ∧ ¬s := by
  unfold correction at *
  grind

theorem conflict (b c s : Prop) (x : correction «rabbi-yochanan-b-napacha» b c s) : ¬correction «rabbi-yochanan-b-napacha» s c b ∧ ¬correction «rabbi-yochanan-b-napacha» b (¬c) s := by
  unfold correction at *
  grind

end Talmud.ResidualOwnership
