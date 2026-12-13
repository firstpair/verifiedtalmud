import VerifiedTalmud.Catalog

namespace Talmud.SelaRecovery
open Catalog
set_option autoImplicit false

def assessment (p u t : Nat) := (0<u ∧ p≤u ∧ ((p=u ∧ t=0) ∨ (p<u ∧ t=50*u)))

theorem jump (p u t : Nat) (x : assessment p u t) : (t=0 ↔ p=u) ∧ (0<t → p+t≥50*u) := by
  unfold assessment at *
  grind

theorem edge (u : Nat) (h : 0<u) : assessment (u-1) u (50*u) ∧ assessment u u 0 ∧ u-1+50*u>u := by
  unfold assessment at *
  grind

end Talmud.SelaRecovery
