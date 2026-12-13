import VerifiedTalmud.Catalog

namespace Talmud.InferenceSource
open Catalog

/- SOURCE: Jerusalem Talmud Peah 2:4:10.
MODELING: Take Samuel’s rule as requiring a basis in study. Contrast an inventory of available evidence with permission to draw the inference from it. -/

def missing (p : Person) (study : Prop) := p=«shmuel-(amora)» ∧ ¬study

def materials (practice : Prop) (homily : Prop) (addition : Prop) (study : Prop) := practice ∨ homily ∨ addition ∨ study

theorem unsupportedInference (practice : Prop) (homily : Prop) (addition : Prop) (study : Prop) : materials practice homily addition study ∧ missing «shmuel-(amora)» study ↔ (practice ∨ homily ∨ addition) ∧ ¬study := by
  unfold missing materials at *
  grind

theorem accumulationInsufficient  : materials True True True False ∧ missing «shmuel-(amora)» False := by
  unfold missing materials at *
  grind

end Talmud.InferenceSource
