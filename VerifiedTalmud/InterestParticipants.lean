import VerifiedTalmud.Catalog

namespace Talmud.InterestParticipants
open Catalog
set_option autoImplicit false

def secondary (p : Person) (g w : Prop) := p=«abaye» ∧ (g ∨ w)

theorem common (g w : Prop) : (secondary «abaye» g w ∧ ¬(g ∧ w)) ↔ (g ↔ ¬w) := by
  unfold secondary at *
  grind

theorem redundant (g w : Prop) (h : secondary «abaye» g w) : (¬secondary «abaye» False w ↔ g ∧ ¬w) := by
  unfold secondary at *
  grind

end Talmud.InterestParticipants
