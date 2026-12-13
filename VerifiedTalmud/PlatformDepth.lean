import VerifiedTalmud.Catalog

namespace Talmud.PlatformDepth
open Catalog
set_option autoImplicit false

def sizes (p : Person) (u n : Nat) := p=«rabbi-oshaya» ∧ (0<u ∧ 4*u≤n)

theorem dispute (u n : Nat) (x : 0<u) : (u≤n ∧ ¬sizes «rabbi-oshaya» u n) ↔ u≤n ∧ n<4*u := by
  unfold sizes at *
  grind

theorem third (u n : Nat) (h : 0<n) (k : n<u) : ¬sizes «rabbi-oshaya» u n ∧ ¬(u≤n) := by
  unfold sizes at *
  grind

end Talmud.PlatformDepth
