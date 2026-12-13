import VerifiedTalmud.Catalog

namespace Talmud.RibMajority
open Catalog
set_option autoImplicit false

def major (p : Person) (l r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ l≤11 ∧ r≤11 ∧ l+r>11

theorem bilateral (l r : Nat) (x : major «rabbi-yochanan-b-napacha» l r) : l>0 ∧ r>0 ∧ (l≥6 ∨ r≥6) := by
  unfold major at *
  grind

theorem boundary (l r : Nat) (x : major «rabbi-yochanan-b-napacha» l r) : ¬major «rabbi-yochanan-b-napacha» (l-1) r ↔ r=12-l := by
  unfold major at *
  grind

end Talmud.RibMajority
