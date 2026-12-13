import VerifiedTalmud.Catalog

namespace Talmud.TwilightReservation
open Catalog
set_option autoImplicit false

def available (p : Person) (w r : Prop) (d : Nat) := (p=«abaye» ∨ p=«rava») ∧ 1≤d ∧ d≤7 ∧ ¬w ∧ r

theorem across (w r : Prop) (d k : Nat) (x : available «abaye» w r d) : available «rava» w r (d+k) ↔ k≤7-d := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold available at *
  grind

theorem distinguish (w r : Prop) (d : Nat) (x : 1≤d) (y : d≤7) : ¬(available «abaye» w r d ↔ available «rava» w (¬r) d) ↔ ¬w := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold available at *
  grind

end Talmud.TwilightReservation
