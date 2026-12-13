import VerifiedTalmud.Catalog

namespace Talmud.SecondLees
open Catalog
set_option autoImplicit false

def second (p : Person) (t f : Prop) := p=«rabbi-meir» ∧ ((f ↔ t))

theorem compete (t f : Prop) (x : second «rabbi-meir» t f) : (f ∧ t ↔ t) ∧ (¬f ↔ ¬t) := by
  unfold second at *
  grind

theorem pair (t f u v : Prop) (x : second «rabbi-meir» t f) (y : second «rabbi-meir» u v) : (f ↔ v) ↔ (t ↔ u) := by
  unfold second at *
  grind

end Talmud.SecondLees
