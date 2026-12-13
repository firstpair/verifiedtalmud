import VerifiedTalmud.Catalog

namespace Talmud.MarriageBlocks
open Catalog
set_option autoImplicit false

def pairing (x y : Nat) := ((x≤2 ∧ y≤2) ∨ (1≤x ∧ x≤5 ∧ 1≤y ∧ y≤5) ∨ (4≤x ∧ x≤9 ∧ 4≤y ∧ y≤9))

theorem bridge (z : Nat) : (pairing 0 z ∧ pairing z 4) ↔ z=1 ∨ z=2 := by
  unfold pairing at *
  grind

theorem failure (x y : Nat) (a : 1≤x) (b : x≤2) (c : 4≤y) (d : y≤5) : pairing 0 x ∧ pairing x y ∧ pairing y 9 ∧ ¬pairing 0 y ∧ ¬pairing x 9 := by
  unfold pairing at *
  grind

end Talmud.MarriageBlocks
