import VerifiedTalmud.Catalog

namespace Talmud.HallowedFood
open Catalog
set_option autoImplicit false

def transfer (p : Person) (h d m : Prop) := p=«rabbi-yaakov-b-acha» ∧ (h → d ∧ m)

theorem both (h d m : Prop) (k : transfer «rabbi-yaakov-b-acha» h d m) (x : h) : d ∧ m ∧ ¬(d → ¬m) := by
  unfold transfer at *
  grind

theorem partialClaim (d m : Prop) : (transfer «rabbi-yaakov-b-acha» False d m ∧ ¬transfer «rabbi-yaakov-b-acha» True d m) ↔ ¬d ∨ ¬m := by
  unfold transfer at *
  grind

end Talmud.HallowedFood
