import VerifiedTalmud.Catalog

namespace Talmud.RefugeAwareness
open Catalog
set_option autoImplicit false

def cities (p : Person) (n : Nat) (i : Prop) := p=«abaye» ∧ ((i ∧ n=6+42) ∨ (¬i ∧ n=6))

theorem additional (n : Nat) (i : Prop) (x : cities «abaye» n i) : (n>6 ↔ i) ∧ (n=48 ↔ i) := by
  unfold cities at *
  grind

theorem ratio (n m : Nat) (x : cities «abaye» n True) (y : cities «abaye» m False) : n=8*m ∧ n-m=42 := by
  unfold cities at *
  grind

end Talmud.RefugeAwareness
