import VerifiedTalmud.Catalog

namespace Talmud.OathPriority
open Catalog
set_option autoImplicit false

def pays (c w b f : Nat) := ((c<w ∧ b=5*f) ∨ (w<c ∧ b=8*f))

theorem comparison (c w b f : Nat) (h : pays c w b f) (k : 0<f) : (c<w ↔ b<6*f) ∧ (w<c ↔ b>6*f) := by
  unfold pays at *
  grind

theorem reverse (c w f : Nat) (a : c<w) (k : 0<f) : pays c w (5*f) f ∧ pays w c (8*f) f ∧ ¬ pays w c (5*f) f := by
  unfold pays at *
  grind

end Talmud.OathPriority
