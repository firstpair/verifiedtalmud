import VerifiedTalmud.Catalog

namespace Talmud.PauseCounsel
open Catalog
set_option autoImplicit false

def restart (p : Person) (v : Prop) (t h : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (v ∧ h≤t)

theorem separation (v : Prop) (t h : Nat) (a : restart «rabbi-yochanan-b-napacha» v t h) : ¬restart «rabbi-yochanan-b-napacha» False t h ∧ restart «rabbi-yochanan-b-napacha» v (t+1) h := by
  unfold restart at *
  grind

theorem critical (v : Prop) (t h : Nat) (p0 : 0<h) : (restart «rabbi-yochanan-b-napacha» v t h ∧ ¬restart «rabbi-yochanan-b-napacha» v (t-1) h) ↔ v ∧ t=h := by
  unfold restart at *
  grind

end Talmud.PauseCounsel
