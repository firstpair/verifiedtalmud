import VerifiedTalmud.Catalog

namespace Talmud.SpeciesOrShape
open Catalog

/- SOURCE: Chullin 92b:3.
MODELING: Jeremiah’s open question. Animal denotes the nonbird species in the comparison. -/

def individual (p : Person) (rounded : Prop) := p=«rabbi-yirmeyah» ∧ rounded

def kind (animal : Prop) := animal

theorem exceptionalAnatomy (rounded : Prop) (animal : Prop) : ¬(individual «rabbi-yirmeyah» rounded ↔ kind animal) ↔ (rounded ∧ ¬animal) ∨ (¬rounded ∧ animal) := by
  unfold individual kind at *
  grind

theorem reversedOutcomes  : individual «rabbi-yirmeyah» True ∧ ¬kind False ∧ ¬individual «rabbi-yirmeyah» False ∧ kind True := by
  unfold individual kind at *
  grind

end Talmud.SpeciesOrShape
