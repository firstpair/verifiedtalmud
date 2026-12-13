import VerifiedTalmud.Catalog

namespace Talmud.AntoninusEvidence
open Catalog
set_option autoImplicit false

def shoe (p : Person) (c g : Prop) := p=«antoninus1» ∧ (c ∨ g)

theorem ambiguity (g : Prop) : (shoe «antoninus1» True g ∧ shoe «antoninus1» False g) ↔ g := by
  unfold shoe at *
  grind

theorem exclusion (c g : Prop) (h : shoe «antoninus1» c g) (x : ¬g) : c ∧ ¬shoe «antoninus1» False g := by
  unfold shoe at *
  grind

end Talmud.AntoninusEvidence
