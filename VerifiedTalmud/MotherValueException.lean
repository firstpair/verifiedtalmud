import VerifiedTalmud.Catalog

namespace Talmud.MotherValueException
open Catalog
set_option autoImplicit false

def reconcile (p : Person) (v s i : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((v ∧ ¬s → ¬i))

theorem necessary (v s i : Prop) (h : reconcile «rabbi-yochanan-b-napacha» v s i) (k : v) (l : i) : s ∧ ¬(v → ¬i) := by
  unfold reconcile at *
  grind

theorem limited (v i : Prop) : reconcile «rabbi-yochanan-b-napacha» v True i ∧ (reconcile «rabbi-yochanan-b-napacha» v False i ↔ ¬v ∨ ¬i) := by
  unfold reconcile at *
  grind

end Talmud.MotherValueException
