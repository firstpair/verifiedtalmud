import VerifiedTalmud.Catalog

namespace Talmud.CourtyardMutualBar
open Catalog
set_option autoImplicit false

def test (n : Nat) (r m : Prop) := ((m → 2≤n ∧ r))

theorem single (n : Nat) (r m : Prop) (x : test n r m) (h : n≤1 ∨ ¬r) : ¬m := by
  unfold test at *
  grind

theorem weaker (n : Nat) (r : Prop) : (test n r True ↔ 2≤n ∧ r) ∧ test n r False := by
  unfold test at *
  grind

end Talmud.CourtyardMutualBar
