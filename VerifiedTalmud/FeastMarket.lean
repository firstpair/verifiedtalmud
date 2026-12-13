import VerifiedTalmud.Catalog

namespace Talmud.FeastMarket
open Catalog
set_option autoImplicit false

def resale (p : Person) (n : Nat) (w : Prop) := p=«rav-ashi» ∧ (n=2 ∨ n=1 ∧ ¬w)

theorem middle (n : Nat) (w : Prop) : ¬(resale «rav-ashi» n w ↔ resale «rav-ashi» n (¬w)) ↔ n=1 := by
  unfold resale at *
  grind

theorem recover (n : Nat) (x : n≤2) : (resale «rav-ashi» n True ↔ n=2) ∧ (¬resale «rav-ashi» n False ↔ n=0) := by
  unfold resale at *
  grind

end Talmud.FeastMarket
