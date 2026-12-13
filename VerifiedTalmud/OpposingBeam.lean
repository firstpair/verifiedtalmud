import VerifiedTalmud.Catalog

namespace Talmud.OpposingBeam
open Catalog
set_option autoImplicit false

def needs (g t : Nat) := (t≤g)

theorem disagreement (g : Nat) : (needs g 3 ∧ ¬ needs g 4) ↔ g=3 := by
  unfold needs at *
  grind

theorem reduction (g k : Nat) (h : 4≤g) : (¬ needs (g-k) 3 ↔ g-3<k) ∧ (¬ needs (g-k) 4 ↔ g-4<k) := by
  unfold needs at *
  grind

end Talmud.OpposingBeam
