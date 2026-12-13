import VerifiedTalmud.Catalog

namespace Talmud.DivorceConditionPersistence
open Catalog

/- SOURCE: Gittin 83a:16–18.
MODELING: Test the scope of Eliezer's concession in the exclusion wording. A condition is modeled as persisting, leaving other barriers and objections apart. -/

def released (p : Person) (exclusion : Prop) (remarried : Prop) (widowed : Prop) (divorced : Prop) := p=Person.eliezer ∧ exclusion ∧ remarried ∧ (widowed ∨ divorced)

theorem secondUnionAlone (exclusion : Prop) (remarried : Prop) (widowed : Prop) (divorced : Prop) : exclusion → remarried → (¬released Person.eliezer exclusion remarried widowed divorced ↔ ¬widowed ∧ ¬divorced) := by
  unfold released at *
  grind

theorem wordingMatters (remarried : Prop) (widowed : Prop) (divorced : Prop) : ¬(released Person.eliezer True remarried widowed divorced ↔ released Person.eliezer False remarried widowed divorced) ↔ remarried ∧ (widowed ∨ divorced) := by
  unfold released at *
  grind

end Talmud.DivorceConditionPersistence
