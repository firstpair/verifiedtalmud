import VerifiedTalmud.Catalog

namespace Talmud.AbyssExclusion
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:7:7.
MODELING: Distinguish an initial corpse-only reading from the reply excluding couch and seat. Conditional on accepting the inference for a carcass. -/

def initial (corpse : Prop) := corpse

def reply (corpse : Prop) (carcass : Prop) (furniture : Prop) := (corpse ∨ carcass) ∧ ¬furniture

theorem newCase (corpse : Prop) (carcass : Prop) (furniture : Prop) : reply corpse carcass furniture ∧ ¬initial corpse ↔ carcass ∧ ¬corpse ∧ ¬furniture := by
  unfold initial reply at *
  grind

theorem scopePreservation (corpse : Prop) (carcass : Prop) (furniture : Prop) : (corpse → ¬furniture) → initial corpse → reply corpse carcass furniture := by
  unfold initial reply at *
  grind

end Talmud.AbyssExclusion
