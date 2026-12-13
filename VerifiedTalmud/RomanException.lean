import VerifiedTalmud.Catalog

namespace Talmud.RomanException
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:1:9.
MODELING: The warning to Todos contrasts grounds for sanction with its imposition absent exceptional standing. Do not infer a general privilege. -/

def warning (p : Person) (leads : Prop) (exceptional : Prop) (ban : Prop) := p=«todos» ∧ leads ∧ (¬exceptional → ban)

def ordinary (leads : Prop) (ban : Prop) := leads → ban

theorem noSanctionInference (leads : Prop) (exceptional : Prop) (ban : Prop) : warning «todos» leads exceptional ban → ¬ban → exceptional := by
  unfold warning at *
  grind

theorem defaultReach (leads : Prop) (exceptional : Prop) (ban : Prop) : warning «todos» leads exceptional ban ∧ ¬ordinary leads ban ↔ leads ∧ exceptional ∧ ¬ban := by
  unfold warning ordinary at *
  grind

end Talmud.RomanException
