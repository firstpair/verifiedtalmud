import VerifiedTalmud.Catalog

namespace Talmud.ExposedFlask
open Catalog

/- SOURCE: Chullin 9b:7–8.
MODELING: In the exposed flask case include the snake possibility given for Gamliel, separately from the weasel and nighttime dew. Model unsuitability alone. -/

def exposedFlask (p : Person) (weasel : Prop) (snake : Prop) (dew : Prop) := p=«rabban-gamliel» ∧ (weasel ∨ snake ∨ dew)

theorem criterion (weasel : Prop) (snake : Prop) (dew : Prop) : exposedFlask «rabban-gamliel» weasel snake dew ∧ ¬exposedFlask «rabban-gamliel» weasel False dew ↔ snake ∧ ¬weasel ∧ ¬dew := by
  unfold exposedFlask at *
  grind

theorem consequence (weasel : Prop) (snake : Prop) (dew : Prop) : exposedFlask «rabban-gamliel» weasel snake dew ∧ ¬exposedFlask «rabban-gamliel» weasel snake False ↔ dew ∧ ¬weasel ∧ ¬snake := by
  unfold exposedFlask at *
  grind

end Talmud.ExposedFlask
