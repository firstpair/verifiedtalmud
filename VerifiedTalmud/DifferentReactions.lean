import VerifiedTalmud.Catalog

namespace Talmud.DifferentReactions
open Catalog

/- SOURCE: Sanhedrin 101a:11–12.
MODELING: Separate the students’ reason to cry from Akiva’s relief on seeing distress after uninterrupted prosperity. Represent reactions of different observers. -/

def students (distress : Prop) (cry : Prop) := distress → cry

def akiva (p : Person) (distress : Prop) (relief : Prop) := p=Person.akiva ∧ (distress → relief)

theorem jointReactions (distress : Prop) (cry : Prop) (relief : Prop) : students distress cry → akiva Person.akiva distress relief → distress → cry ∧ relief := by
  unfold students akiva at *
  grind

theorem exclusivityCost (distress : Prop) (cry : Prop) (relief : Prop) : students distress cry → akiva Person.akiva distress relief → ¬(cry ∧ relief) → ¬distress := by
  unfold students akiva at *
  grind

end Talmud.DifferentReactions
