import VerifiedTalmud.Catalog

namespace Talmud.ReservedFoodEruv
open Catalog

/- SOURCE: Eruvin 49a:10–11.
MODELING: Separate Shmuel's invalidation from Hanina's criticism without invalidation, holding other validity conditions fixed. -/

def strict (p : Person) (otherConditions : Prop) (reserved : Prop) := p=«shmuel-(amora)» ∧ otherConditions ∧ ¬reserved

def lenient (otherConditions : Prop) := otherConditions

theorem outcomeDifference (otherConditions : Prop) (reserved : Prop) : ¬(strict «shmuel-(amora)» otherConditions reserved ↔ lenient otherConditions) ↔ otherConditions ∧ reserved := by
  unfold strict lenient at *
  grind

theorem repairBySharing (otherConditions : Prop) (reserved : Prop) : ¬strict «shmuel-(amora)» otherConditions reserved ∧ strict «shmuel-(amora)» otherConditions False ↔ lenient otherConditions ∧ ¬strict «shmuel-(amora)» otherConditions reserved := by
  unfold strict lenient at *
  grind

end Talmud.ReservedFoodEruv
