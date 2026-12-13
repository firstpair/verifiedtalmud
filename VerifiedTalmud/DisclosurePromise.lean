import VerifiedTalmud.Catalog

namespace Talmud.DisclosurePromise
open Catalog
set_option autoImplicit false

def defense (p : Person) (g a n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬g ∧ (a → n))

theorem notice (g n : Prop) : defense «rabbi-yochanan-b-napacha» g True n ↔ ¬g ∧ n := by
  unfold defense at *
  grind

theorem independent (n : Prop) : (defense «rabbi-yochanan-b-napacha» False False n ∧ ¬defense «rabbi-yochanan-b-napacha» False True n) ↔ ¬n := by
  unfold defense at *
  grind

end Talmud.DisclosurePromise
