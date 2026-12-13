import VerifiedTalmud.Catalog

namespace Talmud.SynagogueLimits
open Catalog
set_option autoImplicit false

def sale (p : Person) (c e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (c ∨ e)

theorem exclude (c e : Prop) (h : ¬c) (x : ¬e) : ¬sale «rabbi-yochanan-b-napacha» c e ∧ sale «rabbi-yochanan-b-napacha» True e ∧ sale «rabbi-yochanan-b-napacha» c True := by
  unfold sale at *
  grind

theorem alternative (c e : Prop) (h : sale «rabbi-yochanan-b-napacha» c e) : (¬c → e) ∧ (¬e → c) := by
  unfold sale at *
  grind

end Talmud.SynagogueLimits
