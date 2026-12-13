import VerifiedTalmud.Catalog

namespace Talmud.ThreeThirds
open Catalog
set_option autoImplicit false

def majority (p : Person) (i t : Nat) := p=«rav-zera» ∧ (t<i)

theorem exclusion (i t z : Nat) : (t<i+z ∧ ¬majority «rav-zera» i t) ↔ i≤t ∧ t-i<z := by
  unfold majority at *
  grind

theorem thirds (n : Nat) (h : 0<n) : ¬majority «rav-zera» n n ∧ majority «rav-zera» (n+n) n ∧ n<n+n := by
  unfold majority at *
  grind

end Talmud.ThreeThirds
