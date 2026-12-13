import VerifiedTalmud.Catalog

namespace Talmud.LaverAmbiguity
open Catalog

/- SOURCE: Zevachim 20a:4–5.
MODELING: Consider the two interpretations of no next-day washing from the unimmersed laver in the report through Rabbi Yohanan. Assume washing from it occurs exactly when needed and possible. -/

def observation (p : Person) (performed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬performed

def execution (needed : Prop) (usable : Prop) (performed : Prop) := performed ↔ needed ∧ usable

theorem competingExplanations (needed : Prop) (usable : Prop) (performed : Prop) : execution needed usable performed → (observation «rabbi-yochanan-b-napacha» performed ↔ ¬needed ∨ ¬usable) := by
  unfold observation execution at *
  grind

theorem decisiveFurtherEvidence (needed : Prop) (usable : Prop) (performed : Prop) : observation «rabbi-yochanan-b-napacha» performed → execution needed usable performed → needed → ¬usable ∧ execution False True performed ∧ execution True False performed := by
  unfold observation execution at *
  grind

end Talmud.LaverAmbiguity
