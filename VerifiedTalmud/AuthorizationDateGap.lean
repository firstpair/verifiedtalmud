import VerifiedTalmud.Catalog

namespace Talmud.AuthorizationDateGap
open Catalog
set_option autoImplicit false

def distinction (p : Person) (e f g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((g ↔ ¬e ∧ f))

theorem antedated (e f g : Prop) (h : distinction «rabbi-yochanan-b-napacha» e f g) (k : g) : ¬(¬e ∧ ¬f) ∧ (¬e ∧ f) := by
  unfold distinction at *
  grind

theorem separate (e g : Prop) (x : distinction «rabbi-yochanan-b-napacha» e True g) (y : distinction «rabbi-yochanan-b-napacha» e False g) : e ∧ ¬g := by
  unfold distinction at *
  grind

end Talmud.AuthorizationDateGap
