import VerifiedTalmud.Catalog

namespace Talmud.OneDesignation
open Catalog
set_option autoImplicit false

def steps (p : Person) (u : Prop) (n : Nat) := p=«rava» ∧ ((u ∧ n=1) ∨ (¬u ∧ n=2))

theorem bound (u : Prop) (n : Nat) (x : steps «rava» u n) : (n≤1 ↔ u) ∧ (1<n ↔ ¬u) := by
  unfold steps at *
  grind

theorem margin (x y k : Nat) (a : steps «rava» True x) (b : steps «rava» False y) : (x≤k ∧ k<y ↔ k=1) := by
  unfold steps at *
  grind

end Talmud.OneDesignation
