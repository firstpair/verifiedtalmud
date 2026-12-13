import VerifiedTalmud.Catalog

namespace Talmud.InterestValuation
open Catalog
set_option autoImplicit false

def charge (p : Person) (a b : Nat) (n t : Prop) := p=«rava» ∧ (n ↔ a<b) ∧ (t ↔ a<b)

theorem coincide (a b : Nat) (n t : Prop) (x : charge «rava» a b n t) : (n ↔ t) ∧ (¬n ↔ b≤a) := by
  unfold charge at *
  grind

theorem change (a b c d : Nat) (n t u v : Prop) (x : charge «rava» a b n t) (y : charge «rava» c d u v) : (n ∧ ¬u ↔ t ∧ ¬v) ∧ (n ∧ ¬u ↔ a<b ∧ d≤c) := by
  unfold charge at *
  grind

end Talmud.InterestValuation
