import VerifiedTalmud.Catalog

namespace Talmud.AtonementCounterexample
open Catalog
set_option autoImplicit false

def extend (p : Person) (k e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬k ∧ (e → k))

theorem deduction (k e : Prop) (x : extend «rabbi-yochanan-b-napacha» k e) : ¬e ∧ ¬(¬k → e) := by
  unfold extend at *
  grind

theorem reverse (k e : Prop) : (¬k ∧ ¬ extend «rabbi-yochanan-b-napacha» k e) ↔ ¬k ∧ e := by
  unfold extend at *
  grind

end Talmud.AtonementCounterexample
