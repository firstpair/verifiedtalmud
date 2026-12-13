import VerifiedTalmud.Catalog

namespace Talmud.GalileeFlock
open Catalog
set_option autoImplicit false

def crossings (p : Person) (n t : Nat) := p=«rabbi-shimon-shezuri» ∧ t=2*n

theorem count (n t : Nat) (h : crossings «rabbi-shimon-shezuri» n t) : t≥n ∧ (t=n ↔ n=0) := by
  unfold crossings at *
  grind

theorem extend (n t k : Nat) (x : crossings «rabbi-shimon-shezuri» n t) : crossings «rabbi-shimon-shezuri» (n+k) (t+2*k) ∧ ¬crossings «rabbi-shimon-shezuri» (n+k) (t+2*k+1) := by
  unfold crossings at *
  grind

end Talmud.GalileeFlock
