import VerifiedTalmud.Catalog

namespace Talmud.StudyAndDecision
open Catalog
set_option autoImplicit false

def analogy (p : Person) (z s r : Prop) (_issue : Prop) := p=«abaye» ∧ ((z → s) ∧ (s → r))

theorem reductio (z s r : Prop) (x : analogy «abaye» z s r False) (h : z) : s ∧ r ∧ ¬(s → ¬z) := by
  unfold analogy at *
  grind

theorem different_question (z s r : Prop) (x : analogy «abaye» z s r False) (h : z) : analogy «abaye» z s r True ∧ ¬(s → False) ∧ r := by
  unfold analogy at *
  grind

end Talmud.StudyAndDecision
