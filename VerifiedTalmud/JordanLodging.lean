import VerifiedTalmud.Catalog

namespace Talmud.JordanLodging
open Catalog
set_option autoImplicit false

def deposit (p : Person) (d n : Nat) := p=«joshua» ∧ ((d=1 ∧ n=12) ∨ (d>1 ∧ n=0))

theorem singleNight (d n : Nat) (h : deposit «joshua» d n) : (0<n ↔ d=1) ∧ n≤12 := by
  unfold deposit at *
  grind

theorem adjacent (d n m : Nat) (h : deposit «joshua» d n) (k : deposit «joshua» (d+1) m) : m=0 ∧ n+m≤12 := by
  unfold deposit at *
  grind

end Talmud.JordanLodging
