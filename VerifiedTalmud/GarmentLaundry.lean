import VerifiedTalmud.Catalog

namespace Talmud.GarmentLaundry
open Catalog
set_option autoImplicit false

def launder (p : Person) (n : Nat) (l d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (n=1 ∨ n=2 ∧ l ∧ d)

theorem second (n : Nat) (l d : Prop) (x : n=1) : (launder «rabbi-yochanan-b-napacha» n l d ∧ ¬launder «rabbi-yochanan-b-napacha» (n+1) l d) ↔ ¬l ∨ ¬d := by
  unfold launder at *
  grind

theorem listMatters (n : Nat) (d : Prop) : (launder «rabbi-yochanan-b-napacha» n True d ∧ ¬launder «rabbi-yochanan-b-napacha» n False d) ↔ n=2 ∧ d := by
  unfold launder at *
  grind

end Talmud.GarmentLaundry
