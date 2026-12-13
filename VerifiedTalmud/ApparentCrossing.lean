import VerifiedTalmud.Catalog

namespace Talmud.ApparentCrossing
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:2:3.
MODELING: Within Samuel's argument take the observed passage to be through Kesil, above or below. Test against the world's continued existence. -/

def prediction (p : Person) (crosses : Prop) (destroyed : Prop) := p=«shmuel-(amora)» ∧ (crosses → destroyed)

def observed (crosses : Prop) (above : Prop) (below : Prop) := crosses ∨ above ∨ below

theorem offThePath (crosses : Prop) (destroyed : Prop) (above : Prop) (below : Prop) : prediction «shmuel-(amora)» crosses destroyed → observed crosses above below → ¬destroyed → ¬crosses ∧ (above ∨ below) := by
  unfold prediction observed at *
  grind

theorem noForcedDirection (crosses : Prop) (destroyed : Prop) (above : Prop) (below : Prop) : ¬below → ¬destroyed → (prediction «shmuel-(amora)» crosses destroyed ∧ observed crosses above below ↔ ¬crosses ∧ above) := by
  unfold prediction observed at *
  grind

end Talmud.ApparentCrossing
