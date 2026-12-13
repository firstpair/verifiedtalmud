import VerifiedTalmud.Catalog

namespace Talmud.RelocationContract
open Catalog
set_option autoImplicit false

def payment (u h : Prop) := ((u ↔ h))

theorem reversal (u h : Prop) : (payment u h ↔ payment (¬u) (¬h)) ∧ ¬(payment u h ↔ payment (¬u) h) := by
  unfold payment at *
  grind

theorem identify (u h : Prop) (x : payment u h) : (¬h ↔ ¬u) ∧ ¬ payment u (¬h) := by
  unfold payment at *
  grind

end Talmud.RelocationContract
