import VerifiedTalmud.Catalog

namespace Talmud.KingHonor
open Catalog
set_option autoImplicit false

def handoff (p : Person) (t k d : Prop) := p=«abaye» ∧ ((t → k ∨ d))

theorem alternative (t k d : Prop) (h : handoff «abaye» t k d) (x : t) (n : ¬d) : k ∧ ¬(k → d) := by
  unfold handoff at *
  grind

theorem necessary (k : Prop) : (handoff «abaye» True k False ∧ handoff «abaye» True k True) ↔ k := by
  unfold handoff at *
  grind

end Talmud.KingHonor
