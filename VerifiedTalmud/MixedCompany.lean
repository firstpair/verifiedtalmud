import VerifiedTalmud.Catalog

namespace Talmud.MixedCompany
open Catalog
set_option autoImplicit false

def additional (p : Person) (c n f : Nat) := p=«rabbi-akiva» ∧ 0<c ∧ 0<f ∧ c+n+f>0

theorem extend (c n f k : Nat) (h : additional «rabbi-akiva» c n f) : additional «rabbi-akiva» c (n+k) f ∧ ¬additional «rabbi-akiva» c n 0 := by
  unfold additional at *
  grind

theorem merge (c n f u v : Nat) (h : 0<c) : additional «rabbi-akiva» c (n+u) (f+v) ↔ additional «rabbi-akiva» c n f ∨ additional «rabbi-akiva» c u v := by
  unfold additional at *
  grind

end Talmud.MixedCompany
