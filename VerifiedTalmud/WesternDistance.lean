import VerifiedTalmud.Catalog

namespace Talmud.WesternDistance
open Catalog
set_option autoImplicit false

def geometry (p : Person) (t m e : Prop) := p=«rabi» ∧ ((t ↔ m) ∧ (¬m → e))

theorem separation (t m e : Prop) (x : geometry «rabi» t m e) (h : ¬e) : t ∧ m := by
  unfold geometry at *
  grind

theorem alternative (e : Prop) : geometry «rabi» False False e ↔ e := by
  unfold geometry at *
  grind

end Talmud.WesternDistance
