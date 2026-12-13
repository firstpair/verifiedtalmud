import VerifiedTalmud.Catalog

namespace Talmud.BetrothalBranches
open Catalog
set_option autoImplicit false

def routes (p : Person) (m f s : Prop) := p=«shimon-bar-yochai» ∧ ((m → s) ∧ (¬m → f))

theorem unconditional (m f s : Prop) (h : routes «shimon-bar-yochai» m f s) : f ∨ s := by
  unfold routes at *
  grind

theorem insufficient (f s : Prop) : (routes «shimon-bar-yochai» True f s ∧ routes «shimon-bar-yochai» False f s) ↔ f ∧ s := by
  unfold routes at *
  grind

end Talmud.BetrothalBranches
