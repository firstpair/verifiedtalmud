import VerifiedTalmud.Catalog

namespace Talmud.TarfonPosture
open Catalog
set_option autoImplicit false

def posture (p : Person) (r s h : Prop) := p=«rabbi-tarfon» ∧ ((r → s) ∧ (r → ¬h))

theorem conflict (r s h : Prop) (x : posture «rabbi-tarfon» r s h) (q : r) : ¬(s → h) ∧ ¬(s ↔ h) := by
  unfold posture at *
  grind

theorem direction (s h : Prop) : (posture «rabbi-tarfon» True s h ∨ posture «rabbi-tarfon» True h s) ↔ ¬(s ↔ h) := by
  unfold posture at *
  grind

end Talmud.TarfonPosture
