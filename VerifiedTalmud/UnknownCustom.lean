import VerifiedTalmud.Catalog

namespace Talmud.UnknownCustom
open Catalog
set_option autoImplicit false

def dismissal (p : Person) (k d e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → k ∨ e) ∧ (e → ¬k))

theorem unknown (k d e : Prop) (x : dismissal «rabbi-yochanan-b-napacha» k d e) (q : ¬k) (h : d) : e ∧ ¬(e ↔ k) := by
  unfold dismissal at *
  grind

theorem ignorance (k d : Prop) : (dismissal «rabbi-yochanan-b-napacha» k d False ↔ (d → k)) ∧ dismissal «rabbi-yochanan-b-napacha» k False False := by
  unfold dismissal at *
  grind

end Talmud.UnknownCustom
