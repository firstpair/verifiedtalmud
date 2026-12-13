import VerifiedTalmud.Catalog

namespace Talmud.CompelledSpinning
open Catalog
set_option autoImplicit false

def quota (p : Person) (n u s : Nat) := p=«rabbi-akiva» ∧ (0<u ∧ s=n-5*u)

theorem precision (n u s : Nat) (x : quota «rabbi-akiva» n u s) : (0<s ∧ s<u ↔ 5*u<n ∧ n<6*u) ∧ s≤n := by
  unfold quota at *
  grind

theorem edge (n u s : Nat) (x : quota «rabbi-akiva» n u s) (h : 5*u≤n) : quota «rabbi-akiva» (n+1) u (s+1) ∧ (s=0 ↔ n=5*u) := by
  unfold quota at *
  grind

end Talmud.CompelledSpinning
