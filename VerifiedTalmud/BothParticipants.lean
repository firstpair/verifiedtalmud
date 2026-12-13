import VerifiedTalmud.Catalog

namespace Talmud.BothParticipants
open Catalog
set_option autoImplicit false

def admissible (p : Person) (s i : Prop) := p=«rava» ∧ s ∧ ¬i

theorem split (s i : Prop) (a : admissible «rava» s i) : ¬(s → i) ∧ ¬(¬i → ¬s) := by
  unfold admissible at *
  grind

theorem pair (s i : Prop) (a : admissible «rava» s i) (t : Prop) : (s ∧ t ∧ ¬i ↔ t) := by
  unfold admissible at *
  grind

end Talmud.BothParticipants
