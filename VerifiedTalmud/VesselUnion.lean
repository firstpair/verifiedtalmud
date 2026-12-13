import VerifiedTalmud.Catalog

namespace Talmud.VesselUnion
open Catalog
set_option autoImplicit false

def affected (p : Person) (n t x : Nat) := p=«rabbi-akiva» ∧ 0<t ∧ t≤n ∧ x=n

theorem untouched (n t x : Nat) (h : affected «rabbi-akiva» n t x) : x-t=n-t ∧ (x>t ↔ t<n) := by
  unfold affected at *
  grind

theorem add (n t x k : Nat) (a : affected «rabbi-akiva» n t x) : affected «rabbi-akiva» (n+k) t (x+k) ∧ (affected «rabbi-akiva» (n+k) t x ↔ k=0) := by
  unfold affected at *
  grind

end Talmud.VesselUnion
