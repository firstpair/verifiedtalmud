import VerifiedTalmud.Catalog

namespace Talmud.FiberWork
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 5:6:6.
MODELING: Classify requests composed of the stated tasks. A demand is fully supported only when each included task is within the quoted authority. No voluntary work is at issue. -/

def full (wool : Prop) (flax : Prop) := wool ∧ ¬flax

def someTask (wool : Prop) (flax : Prop) := wool ∨ flax

theorem blockedDemand (wool : Prop) (flax : Prop) : someTask wool flax → (¬full wool flax ↔ flax) := by
  unfold full someTask at *
  grind

theorem mixedRequest (wool : Prop) (flax : Prop) : ¬full wool flax ∧ full wool False ↔ wool ∧ flax := by
  unfold full at *
  grind

end Talmud.FiberWork
