import VerifiedTalmud.Catalog

namespace Talmud.DoubleOversight
open Catalog
set_option autoImplicit false

def count (p : Person) (n x : Nat) (s : Prop) := p=«rav-ashi» ∧ 0<n ∧ (s → x=1) ∧ (¬s → x=n)

theorem overlap (n x : Nat) : count «rav-ashi» n x True ∧ count «rav-ashi» n x False ↔ n=1 ∧ x=1 := by
  unfold count at *
  grind

theorem spread (n x y : Nat) (h : count «rav-ashi» n x True) (k : count «rav-ashi» n y False) : y-x=n-1 ∧ (x<y ↔ 1<n) := by
  unfold count at *
  grind

end Talmud.DoubleOversight
