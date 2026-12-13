import VerifiedTalmud.Catalog

namespace Talmud.WitnessTimingCost
open Catalog
set_option autoImplicit false

def timing (p : Person) (v t : Nat) (z : Prop) := p=«rabbah-b-nachmani» ∧ (v≤t ∧ z)

theorem earlier (v t : Nat) (z : Prop) (x : timing «rabbah-b-nachmani» v t z) : ¬timing «rabbah-b-nachmani» v (t-1) z ↔ t=v ∧ 0<t := by
  unfold timing at *
  grind

theorem alternative (v t : Nat) (z : Prop) (x : timing «rabbah-b-nachmani» v t z) : ¬timing «rabbah-b-nachmani» v (t+1) False ∧ timing «rabbah-b-nachmani» v (t+1) z := by
  unfold timing at *
  grind

end Talmud.WitnessTimingCost
