import VerifiedTalmud.Catalog

namespace Talmud.DistinctSukkotPosition
open Catalog

/- SOURCE: Beitzah 19b:11.
MODELING: Treat the intermediate day as already permitted in the first opinion. The Gemara's inference requires Elazar son of Shimon to add a case and the two time classes to exhaust the alternatives. Voluntary tracks the wider category. -/

def position (p : Person) (middle : Prop) (festival : Prop) (voluntary : Prop) := p=«rabbi-elazar-b-shimon» ∧ (middle ∨ festival) ∧ (festival → voluntary)

def novel (middle : Prop) (festival : Prop) := ¬(middle ∧ ¬festival)

theorem whatNoveltyForces (middle : Prop) (festival : Prop) (voluntary : Prop) : position «rabbi-elazar-b-shimon» middle festival voluntary → novel middle festival → festival ∧ voluntary := by
  unfold position novel at *
  grind

theorem whyDistinctnessMatters (middle : Prop) (festival : Prop) (voluntary : Prop) : ¬voluntary → (position «rabbi-elazar-b-shimon» middle festival voluntary ↔ middle ∧ ¬festival ∧ ¬novel middle festival) := by
  unfold position novel at *
  grind

end Talmud.DistinctSukkotPosition
