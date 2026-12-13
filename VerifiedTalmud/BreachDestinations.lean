import VerifiedTalmud.Catalog

namespace Talmud.BreachDestinations
open Catalog

/- SOURCE: Eruvin 95a:12.
MODELING: Use Anan's report of Samuel. Follow the English assignment of the two unnamed decisions to karmelit and public domain respectively. -/

def reading (p : Person) (intermediate : Prop) (lenient : Prop) := p=«shmuel-(amora)» ∧ (lenient ↔ intermediate)

theorem reconcilingVerdicts (intermediate : Prop) (lenient : Prop) : reading «shmuel-(amora)» intermediate lenient → ∀ d : Prop, reading «shmuel-(amora)» d (¬lenient) → ¬(intermediate ↔ d) := by
  unfold reading at *
  grind

theorem sameWallIsInsufficient (intermediate : Prop) (lenient : Prop) : reading «shmuel-(amora)» intermediate lenient → lenient → ¬reading «shmuel-(amora)» (¬intermediate) True ∧ reading «shmuel-(amora)» (¬intermediate) False := by
  unfold reading at *
  grind

end Talmud.BreachDestinations
