import VerifiedTalmud.Catalog

namespace Talmud.ShipMotion
open Catalog
set_option autoImplicit false

def acquire (p : Person) (l d : Nat) := p=«rav» ∧ d>0 ∨ p=«shmuel-(amora)» ∧ l≤d

theorem separation (l d : Nat) : (acquire «rav» l d ∧ ¬acquire «shmuel-(amora)» l d) ↔ 0<d ∧ d<l := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold acquire at *
  grind

theorem finish (l d k : Nat) (x : acquire «rav» l d) (y : ¬acquire «shmuel-(amora)» l d) : (acquire «shmuel-(amora)» l (d+k) ↔ l-d≤k) ∧ acquire «rav» l (d+k) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold acquire at *
  grind

end Talmud.ShipMotion
