import VerifiedTalmud.Catalog

namespace Talmud.FormerDistance
open Catalog
set_option autoImplicit false

def interpret (p : Person) (o f n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((f ↔ o) ∧ (n ↔ ¬o))

theorem distinct (o f n : Prop) (x : interpret «rabbi-yochanan-b-napacha» o f n) : f≠n ∧ (f ∨ n) := by
  unfold interpret at *
  grind

theorem compare (o f n u v : Prop) (h : interpret «rabbi-yochanan-b-napacha» o f n) (k : interpret «rabbi-yochanan-b-napacha» (¬o) u v) : (f ↔ v) ∧ (n ↔ u) := by
  unfold interpret at *
  grind

end Talmud.FormerDistance
