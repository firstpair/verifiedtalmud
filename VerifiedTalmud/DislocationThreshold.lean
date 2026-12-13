import VerifiedTalmud.Catalog

namespace Talmud.DislocationThreshold
open Catalog
set_option autoImplicit false

def disqualifies (p : Person) (s _d : Prop) := p=«rava» ∧ s

theorem contrast (s d : Prop) (h : d → s) : ¬(disqualifies «rava» s d ↔ d) ↔ s ∧ ¬d := by
  unfold disqualifies at *
  grind

theorem threeViews (s d : Prop) (h : d → s) (k : ¬disqualifies «rava» s d) : ¬d ∧ ¬s := by
  unfold disqualifies at *
  grind

end Talmud.DislocationThreshold
