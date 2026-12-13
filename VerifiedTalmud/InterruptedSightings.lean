import VerifiedTalmud.Catalog

namespace Talmud.InterruptedSightings
open Catalog
set_option autoImplicit false

def contrast (p : Person) (n : Nat) (a b : Prop) := p=«rabbi-yudan» ∧ (0<n ∧ (a ↔ 2+n≥3) ∧ (b ↔ n≥3))

theorem gap (n : Nat) (a b : Prop) (h : contrast «rabbi-yudan» n a b) : (a ∧ ¬b) ↔ n≤2 := by
  unfold contrast at *
  grind

theorem convergence (n : Nat) (a b : Prop) (h : contrast «rabbi-yudan» n a b) : (a ↔ b) ↔ n≥3 := by
  unfold contrast at *
  grind

end Talmud.InterruptedSightings
