import VerifiedTalmud.Catalog

namespace Talmud.KeniteScribes
open Catalog
set_option autoImplicit false

def link (p : Person) (s k j r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s → k) ∧ (k → j) ∧ (s ∧ j → r))

theorem trace (s k j r : Prop) (x : link «rabbi-yochanan-b-napacha» s k j r) (a : s) : j ∧ r := by
  unfold link at *
  grind

theorem limit : link «rabbi-yochanan-b-napacha» False True True False ∧ link «rabbi-yochanan-b-napacha» False True True True := by
  unfold link at *
  grind

end Talmud.KeniteScribes
