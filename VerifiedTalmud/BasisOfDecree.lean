import VerifiedTalmud.Catalog

namespace Talmud.BasisOfDecree
open Catalog

/- SOURCE: Niddah 72a:17.
MODELING: Model Abaye’s presentation of the question as a demand for adequate grounds. The particular analogy needs an observation. Other grounds remain open. -/

def objection (p : Person) (observed : Prop) (analogy : Prop) := p=abaye ∧ (analogy → observed)

def justified (analogy : Prop) (other : Prop) (decree : Prop) := decree → analogy ∨ other

theorem newGroundNeeded (observed : Prop) (analogy : Prop) (other : Prop) (decree : Prop) : objection abaye observed analogy → justified analogy other decree → decree → ¬observed → other := by
  unfold objection justified at *
  grind

theorem positiveLimit (observed : Prop) (analogy : Prop) (other : Prop) (decree : Prop) : observed → ¬other → decree → (justified analogy other decree ↔ analogy) := by
  unfold justified at *
  grind

end Talmud.BasisOfDecree
