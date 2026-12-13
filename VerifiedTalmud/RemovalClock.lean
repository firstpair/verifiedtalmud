import VerifiedTalmud.Catalog

namespace Talmud.RemovalClock
open Catalog
set_option autoImplicit false

def removal (p : Person) (l e m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((l → e) ∧ (e → ¬m))

theorem conflict (l e m : Prop) (x : removal «rabbi-yochanan-b-napacha» l e m) (h : m) : ¬l ∧ ¬e := by
  unfold removal at *
  grind

theorem answer (l e : Prop) : (removal «rabbi-yochanan-b-napacha» l e False ∧ ¬removal «rabbi-yochanan-b-napacha» l e True) ↔ e := by
  unfold removal at *
  grind

end Talmud.RemovalClock
