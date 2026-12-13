import VerifiedTalmud.Catalog

namespace Talmud.LifetimeHope
open Catalog
set_option autoImplicit false

def hope (p : Person) (t d : Nat) (h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((t<d → h) ∧ (d≤t → ¬h))

theorem interval (t d : Nat) (h : Prop) (x : hope «rabbi-yochanan-b-napacha» t d h) : (h ↔ t<d) ∧ (¬h ↔ d≤t) := by
  unfold hope at *
  grind

theorem loss (t d k : Nat) (h a : Prop) (x : hope «rabbi-yochanan-b-napacha» t d h) (y : hope «rabbi-yochanan-b-napacha» (t+k) d a) : (a → h) ∧ (h ∧ ¬a ↔ t<d ∧ d≤t+k) := by
  unfold hope at *
  grind

end Talmud.LifetimeHope
