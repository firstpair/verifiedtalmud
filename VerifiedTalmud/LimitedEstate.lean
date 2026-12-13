import VerifiedTalmud.Catalog

namespace Talmud.LimitedEstate
open Catalog
set_option autoImplicit false

def share (p : Person) (m b s : Prop) := p=«abaye» ∧ (m ∧ s ∨ ¬m ∧ b)

theorem unborn (m : Prop) : ¬share «abaye» m False False ∧ ¬share «abaye» (¬m) False False := by
  unfold share at *
  grind

theorem sensitive (m b s : Prop) : ¬(share «abaye» m b s ↔ share «abaye» (¬m) b s) ↔ ¬(b ↔ s) := by
  unfold share at *
  grind

end Talmud.LimitedEstate
