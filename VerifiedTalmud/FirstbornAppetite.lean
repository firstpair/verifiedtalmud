import VerifiedTalmud.Catalog

namespace Talmud.FirstbornAppetite
open Catalog
set_option autoImplicit false

def firstborn (p : Person) (f e : Prop) := p=«rabi» ∧ f ∧ ¬e ∨ p=«rabbi-yonah» ∧ f ∧ e

theorem refute (f a : Prop) (g b : Prop) (x : firstborn «rabi» f a) (y : firstborn «rabbi-yonah» g b) : (f ↔ g) ∧ ¬(a ↔ b) := by
  have distinct : «rabi» ≠ «rabbi-yonah» := by decide
  unfold firstborn at *
  grind

theorem uniform (rule : Prop → Prop) : ¬(firstborn «rabi» True (rule True) ∧ firstborn «rabbi-yonah» True (rule True)) := by
  have distinct : «rabi» ≠ «rabbi-yonah» := by decide
  unfold firstborn at *
  grind

end Talmud.FirstbornAppetite
