import VerifiedTalmud.Catalog

namespace Talmud.AdinoContexts
open Catalog

/- SOURCE: Moed Katan 16b:26.
MODELING: Read Adino here as an epithet of David. Treat softness and hardness as opposite idealized responses to the two contexts. -/

def portrait (p : Person) (studying : Prop) (departing : Prop) (gentle : Prop) := p=«king-david» ∧ (studying → gentle) ∧ (departing → ¬gentle)

theorem contextSeparation (studying : Prop) (departing : Prop) (gentle : Prop) : portrait «king-david» studying departing gentle → ¬(studying ∧ departing) := by
  unfold portrait at *
  grind

theorem recoverContext (studying : Prop) (departing : Prop) (gentle : Prop) : portrait «king-david» studying departing gentle → studying ∨ departing → (gentle ↔ studying) := by
  unfold portrait at *
  grind

end Talmud.AdinoContexts
