import VerifiedTalmud.Catalog

namespace Talmud.ResidentClock
open Catalog
set_option autoImplicit false

def resident (p : Person) (d m : Nat) (a b : Prop) := p=«rava» ∧ ((a ↔ 30≤d) ∧ (b ↔ 12≤m) ∧ (12≤m → 30≤d))

theorem interval (d m : Nat) (a b : Prop) (h : resident «rava» d m a b) : (a ∧ ¬b ↔ 30≤d ∧ m<12) ∧ (b → a) := by
  unfold resident at *
  grind

theorem extension (d m x y : Nat) (a b c e : Prop) (h : resident «rava» d m a b) (k : resident «rava» x y c e) (u : d≤x) (v : m≤y) : (b → c ∧ e) ∧ (a → c) := by
  unfold resident at *
  grind

end Talmud.ResidentClock
