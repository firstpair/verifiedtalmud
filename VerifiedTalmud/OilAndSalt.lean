import VerifiedTalmud.Catalog

namespace Talmud.OilAndSalt
open Catalog

/- SOURCE: Shabbat 66b:13–14.
MODELING: Distinguish Hama bar Gurya’s jointly permitted materials from the separate fallback in the following account. Model availability only. -/

def pair (p : Person) (oil : Prop) (salt : Prop) := p=«rav-hama-b-gurya» ∧ oil ∧ salt

def alternative (oil : Prop) (salt : Prop) (fallback : Prop) := fallback ∧ ¬(oil ∧ salt)

theorem needAlternate (oil : Prop) (salt : Prop) (fallback : Prop) : (oil ↔ ¬salt) → ¬pair «rav-hama-b-gurya» oil salt ∧ (alternative oil salt fallback ↔ fallback) := by
  unfold pair alternative at *
  grind

theorem exhaustion (oil : Prop) (salt : Prop) (fallback : Prop) : ¬(pair «rav-hama-b-gurya» oil salt ∨ alternative oil salt fallback) ↔ (¬oil ∨ ¬salt) ∧ ¬fallback := by
  unfold pair alternative at *
  grind

end Talmud.OilAndSalt
