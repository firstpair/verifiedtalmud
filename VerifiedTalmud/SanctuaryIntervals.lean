import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryIntervals
open Catalog
set_option autoImplicit false

def entries (p : Person) (n y : Nat) := p=«abba-shaul» ∧ ((n=1 ∧ y=7) ∨ (n=2 ∧ y=7) ∨ (n=1 ∧ y=50))

theorem rare (n y : Nat) (h : entries «abba-shaul» n y) : 3*n<y := by
  unfold entries at *
  grind

theorem maximum (n y : Nat) (h : entries «abba-shaul» n y) : 7*n≤2*y ∧ (7*n=2*y ↔ n=2) := by
  unfold entries at *
  grind

end Talmud.SanctuaryIntervals
