import VerifiedTalmud.Catalog

namespace Talmud.BlessingCup
open Catalog
set_option autoImplicit false

def cup (p : Person) (i o f m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (i ∧ o ∧ f ∧ m)

theorem washing (i o f m : Prop) (x : i) (y : f) (z : m) : (cup «rabbi-yochanan-b-napacha» i o f m ↔ o) ∧ ¬cup «rabbi-yochanan-b-napacha» i False f m := by
  unfold cup at *
  grind

theorem missing (i o f m : Prop) (x : i ∧ o) : ¬cup «rabbi-yochanan-b-napacha» i o f m ↔ ¬f ∨ ¬m := by
  unfold cup at *
  grind

end Talmud.BlessingCup
