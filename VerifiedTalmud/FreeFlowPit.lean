import VerifiedTalmud.Catalog

namespace Talmud.FreeFlowPit
open Catalog

/- SOURCE: Gittin 60b:10–12.
MODELING: Compare only disputed priority when a dam is needed. In natural flow no exclusive priority constraint, as illustrated by the pit. -/

def upstream (p : Person) (dam : Prop) (upperFirst : Prop) := p=«shmuel-(amora)» ∧ (dam → upperFirst)

def downstream (p : Person) (dam : Prop) (upperFirst : Prop) := p=rav ∧ (dam → ¬upperFirst)

theorem jointCompatibility (dam : Prop) (upperFirst : Prop) : upstream «shmuel-(amora)» dam upperFirst ∧ downstream rav dam upperFirst ↔ ¬dam := by
  unfold upstream downstream at *
  grind

theorem nondecisiveExample (dam : Prop) (upperFirst : Prop) : upperFirst → (downstream rav dam upperFirst ↔ ¬dam) ∧ upstream «shmuel-(amora)» dam upperFirst := by
  unfold upstream downstream at *
  grind

end Talmud.FreeFlowPit
