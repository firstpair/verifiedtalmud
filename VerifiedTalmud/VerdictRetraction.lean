import VerifiedTalmud.Catalog

namespace Talmud.VerdictRetraction
open Catalog
set_option autoImplicit false

def retract (p : Person) (v t : Nat) := p=«rava» ∧ t<v

theorem delay (v t k : Nat) (x : retract «rava» v t) : retract «rava» v (t+k) ↔ k<v-t := by
  unfold retract at *
  grind

theorem crossing (v t u : Nat) (x : retract «rava» v t) (y : ¬retract «rava» v u) : t<u ∧ u-t≥v-t := by
  unfold retract at *
  grind

end Talmud.VerdictRetraction
