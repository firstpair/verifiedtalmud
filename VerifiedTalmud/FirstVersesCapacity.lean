import VerifiedTalmud.Catalog

namespace Talmud.FirstVersesCapacity
open Catalog
set_option autoImplicit false

def attention (n : Nat) (i : Prop) := ((i ↔ 3≤n))

theorem difference (n m : Nat) (i j : Prop) (x : attention n i) (y : attention m j) (k : n≤m) : (i≠j ↔ n<3 ∧ 3≤m) := by
  unfold attention at *
  grind

theorem oneMore (n : Nat) (i j : Prop) (x : attention n i) (y : attention (n+1) j) : (¬i ∧ j ↔ n=2) := by
  unfold attention at *
  grind

end Talmud.FirstVersesCapacity
