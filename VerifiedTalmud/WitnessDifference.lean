import VerifiedTalmud.Catalog

namespace Talmud.WitnessDifference
open Catalog
set_option autoImplicit false

def excess (p : Person) (e t x : Nat) := p=«rava» ∧ t≤e ∧ t+x=e

theorem value (e t x : Nat) (h : excess «rava» e t x) : x=e-t ∧ (0<x ↔ t<e) := by
  unfold excess at *
  grind

theorem shift (e t x k : Nat) (h : excess «rava» e t x) : excess «rava» (e+k) (t+k) x ∧ excess «rava» (e+k) t (x+k) := by
  unfold excess at *
  grind

end Talmud.WitnessDifference
