import VerifiedTalmud.Catalog

namespace Talmud.GleaningInference
open Catalog

/- SOURCE: Gittin 47a:11–13.
MODELING: Rabbah's argument tests ownerless gleanings against a case where express renunciation changes tithe liability. Keep the suggested identification provisional. -/

def gleaningInference (p : Person) (automatic : Prop) (express : Prop) := p=«rabbah-b-nachmani» ∧ (¬(automatic ∨ express))

theorem criterion (automatic : Prop) : gleaningInference «rabbah-b-nachmani» automatic False ∧ ¬gleaningInference «rabbah-b-nachmani» automatic True ↔ ¬automatic := by
  unfold gleaningInference at *
  grind

theorem consequence (automatic : Prop) : ¬gleaningInference «rabbah-b-nachmani» automatic False ↔ automatic := by
  unfold gleaningInference at *
  grind

end Talmud.GleaningInference
