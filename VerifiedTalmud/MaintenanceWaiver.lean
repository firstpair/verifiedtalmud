import VerifiedTalmud.Catalog

namespace Talmud.MaintenanceWaiver
open Catalog
set_option autoImplicit false

def optOut (p : Person) (m e : Prop) := p=«rav» ∧ ¬m ∧ ¬e

theorem exchange (m e : Prop) : ¬optOut «rav» m e ↔ m ∨ e := by
  unfold optOut at *
  grind

theorem unilateral (m e : Prop) (h : m ↔ ¬e) : ¬optOut «rav» m e ∧ optOut «rav» False False := by
  unfold optOut at *
  grind

end Talmud.MaintenanceWaiver
