import VerifiedTalmud.Catalog

namespace Talmud.FourMilBoundary
open Catalog
set_option autoImplicit false

def road (p : Person) (d : Nat) (a b : Prop) := p=«rabbi-chiyya-b-abba» ∧ ((a ↔ d<4) ∧ (b ↔ d≤4))

theorem boundary (d : Nat) (a b : Prop) (x : road «rabbi-chiyya-b-abba» d a b) : (¬a ∧ b ↔ d=4) ∧ (a → b) := by
  unfold road at *
  grind

theorem transition (d : Nat) (a b c e : Prop) (x : road «rabbi-chiyya-b-abba» d a b) (y : road «rabbi-chiyya-b-abba» (d+1) c e) : (a ↔ e) ∧ (b ∧ ¬e ↔ d=4) := by
  unfold road at *
  grind

end Talmud.FourMilBoundary
