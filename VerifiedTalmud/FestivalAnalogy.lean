import VerifiedTalmud.Catalog

namespace Talmud.FestivalAnalogy
open Catalog

/- SOURCE: Makkot 23a:4.
MODELING: Eleazar ben Azaryah’s juxtaposition as an evaluative comparison. Do not infer actual conduct from the analogy. -/

def comparison (p : Person) (contempt : Prop) (compared : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (contempt → compared)

theorem limit (contempt : Prop) (compared : Prop) (actual : Prop) : comparison «rabbi-elazar-b-azaryah» contempt compared → contempt → ¬actual → ¬(compared ↔ actual) := by
  unfold comparison at *
  grind

theorem unstatedConverse (contempt : Prop) (compared : Prop) : comparison «rabbi-elazar-b-azaryah» contempt compared ∧ ¬(compared → contempt) ↔ compared ∧ ¬contempt := by
  unfold comparison at *
  grind

end Talmud.FestivalAnalogy
