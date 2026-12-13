import VerifiedTalmud.Catalog

namespace Talmud.WashingSlope
open Catalog
set_option autoImplicit false

def veto (p : Person) (s w v : Prop) := p=«rebbi-mattaniah» ∧ ((v ↔ s ∨ ¬w))

theorem runoff (s w v : Prop) (x : veto «rebbi-mattaniah» s w v) (q : w) : (v ↔ s) ∧ (¬v → ¬s) := by
  unfold veto at *
  grind

theorem locale (s v : Prop) : (veto «rebbi-mattaniah» s True v ∧ veto «rebbi-mattaniah» s False v) ↔ s ∧ v := by
  unfold veto at *
  grind

end Talmud.WashingSlope
