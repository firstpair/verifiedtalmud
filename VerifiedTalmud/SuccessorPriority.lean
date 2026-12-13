import VerifiedTalmud.Catalog

namespace Talmud.SuccessorPriority
open Catalog
set_option autoImplicit false

def later (p : Person) (d s g : Nat) := p=«abaye» ∧ s≤d ∧ d<g

theorem precedence (d s g : Nat) (h : later «abaye» d s g) : s<g ∧ ¬later «abaye» d s d := by
  unfold later at *
  grind

theorem gap (d s g : Nat) (h : later «abaye» d s g) : g-s=(d-s)+(g-d) ∧ (g-s=1 → s=d) := by
  unfold later at *
  grind

end Talmud.SuccessorPriority
