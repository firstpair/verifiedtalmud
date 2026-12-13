import VerifiedTalmud.Catalog

namespace Talmud.AcquiredBond
open Catalog
set_option autoImplicit false

def branches (p : Person) (m f s : Prop) := p=«shimon-bar-yochai» ∧ ((m → f ∧ s) ∧ (¬m → ¬f ∧ s))

theorem invariant (m f s : Prop) (x : branches «shimon-bar-yochai» m f s) : s ∧ (f ↔ m) := by
  unfold branches at *
  grind

theorem unknown (f s : Prop) : (¬(branches «shimon-bar-yochai» True f s ∨ branches «shimon-bar-yochai» False f s) ↔ ¬s) ∧ ¬(branches «shimon-bar-yochai» True f s ∧ branches «shimon-bar-yochai» False f s) := by
  unfold branches at *
  grind

end Talmud.AcquiredBond
