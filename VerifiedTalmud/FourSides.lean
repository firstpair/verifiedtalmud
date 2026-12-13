import VerifiedTalmud.Catalog

namespace Talmud.FourSides
open Catalog
set_option autoImplicit false

def sides (p : Person) (n k : Nat) := p=«rav-zera» ∧ (n+k=4)

theorem finish (n k : Nat) (x : sides «rav-zera» n k) : n≤4 ∧ k=4-n ∧ (k=0 ↔ n=4) := by
  unfold sides at *
  grind

theorem versusBeam (n : Nat) (x : 0<n) (y : n≤4) : (¬sides «rav-zera» n 0 ↔ n≤3) ∧ sides «rav-zera» n (4-n) := by
  unfold sides at *
  grind

end Talmud.FourSides
