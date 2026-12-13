import VerifiedTalmud.Catalog

namespace Talmud.BasinRemainder
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (u c w : Nat) (second : Prop) := p=«rava» ∧ u≤c ∧ (u≤w ∨ second)

theorem separate (u c w : Nat) : (sufficient «rava» u c w True ∧ ¬sufficient «rava» u c w False) ↔ w<u ∧ u≤c := by
  unfold sufficient at *
  grind

theorem capacity (u c w : Nat) (y : sufficient «rava» u c w False) (d : Nat) : sufficient «rava» u c (w-d) True ∧ (sufficient «rava» u c (w-d) False ↔ u+d≤w ∨ u=0) := by
  unfold sufficient at *
  grind

end Talmud.BasinRemainder
