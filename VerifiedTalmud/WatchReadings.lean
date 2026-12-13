import VerifiedTalmud.Catalog

namespace Talmud.WatchReadings
open Catalog
set_option autoImplicit false

def services (p : Person) (q r : Nat) (v : Prop) := p=«rabbi-meir» ∧ (q=2 ∧ (v ∧ r=2 ∨ ¬v ∧ r=1))

theorem identify (q r : Nat) (v : Prop) (h : services «rabbi-meir» q r v) : (q=r ↔ v) ∧ r≤q := by
  unfold services at *
  grind

theorem swap (q r a : Nat) (v : Prop) (h : services «rabbi-meir» q r v) (k : services «rabbi-meir» q a (¬v)) : r+a=3 ∧ r≠a := by
  unfold services at *
  grind

end Talmud.WatchReadings
