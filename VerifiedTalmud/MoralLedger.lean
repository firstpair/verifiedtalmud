import VerifiedTalmud.Catalog

namespace Talmud.MoralLedger
open Catalog
set_option autoImplicit false

def compare (p : Person) (c r g l : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (c<r ∧ g<l)

theorem net (c r g l : Nat) (h : compare «rabbi-yochanan-b-napacha» c r g l) : c+g<r+l ∧ 0<(r-c)+(l-g) := by
  unfold compare at *
  grind

theorem converse (c r g l : Nat) (h : c+g<r+l) (k : ¬compare «rabbi-yochanan-b-napacha» c r g l) : (r≤c ∧ g<l) ∨ (l≤g ∧ c<r) := by
  unfold compare at *
  grind

end Talmud.MoralLedger
