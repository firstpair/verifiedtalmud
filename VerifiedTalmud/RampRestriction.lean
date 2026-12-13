import VerifiedTalmud.Catalog

namespace Talmud.RampRestriction
open Catalog
set_option autoImplicit false

def divide (p : Person) (n : Nat) (u : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (n=1 ∧ u ∨ n=2)

theorem pair (n : Nat) (u : Prop) : (divide «rabbi-yishmael-b-elisha» n u ∧ ¬(n=1 ∧ u)) ↔ n=2 := by
  unfold divide at *
  grind

theorem sensitivity (n : Nat) : (divide «rabbi-yishmael-b-elisha» n True ∧ ¬divide «rabbi-yishmael-b-elisha» n False) ↔ n=1 := by
  unfold divide at *
  grind

end Talmud.RampRestriction
