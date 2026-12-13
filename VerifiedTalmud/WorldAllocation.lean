import VerifiedTalmud.Catalog

namespace Talmud.WorldAllocation
open Catalog
set_option autoImplicit false

def worlds (p : Person) (t f : Prop) := p=«ahab» ∧ t ∧ ¬f ∨ p=«rabbi-chanina-b-dosa» ∧ ¬t ∧ f

theorem separation (t f : Prop) (x : worlds «ahab» t f ∨ worlds «rabbi-chanina-b-dosa» t f) : ¬(t ↔ f) ∧ (t ↔ worlds «ahab» t f) := by
  have distinct : «ahab» ≠ «rabbi-chanina-b-dosa» := by decide
  unfold worlds at *
  grind

theorem limits (t f : Prop) : (¬worlds «ahab» t f ∧ ¬worlds «rabbi-chanina-b-dosa» t f) ↔ (t ↔ f) := by
  have distinct : «ahab» ≠ «rabbi-chanina-b-dosa» := by decide
  unfold worlds at *
  grind

end Talmud.WorldAllocation
