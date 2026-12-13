import VerifiedTalmud.Catalog

namespace Talmud.TwoObjections
open Catalog
set_option autoImplicit false

def grounds (p : Person) (s g v : Prop) := p=«rava» ∧ ((s → ¬v) ∧ (g → ¬v))

theorem independent (s g v : Prop) (x : grounds «rava» s g v) : (v → ¬s ∧ ¬g) ∧ (¬s ∧ g → ¬v) := by
  unfold grounds at *
  grind

theorem scope (s g : Prop) : (grounds «rava» s g True ↔ ¬s ∧ ¬g) ∧ grounds «rava» s g False := by
  unfold grounds at *
  grind

end Talmud.TwoObjections
