import VerifiedTalmud.Catalog

namespace Talmud.DamageCeiling
open Catalog
set_option autoImplicit false

def capped (b d x : Nat) := (x=min b d)

theorem difference (b d x : Nat) (h : capped b d x) : (x<d ↔ b<d) ∧ d-x=d-b := by
  unfold capped at *
  grind

theorem flat (b d e : Nat) (h : b≤d) (k : d<e) : capped b d b ∧ capped b e b ∧ ¬ capped b e e := by
  unfold capped at *
  grind

end Talmud.DamageCeiling
