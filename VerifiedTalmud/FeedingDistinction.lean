import VerifiedTalmud.Catalog

namespace Talmud.FeedingDistinction
open Catalog

/- SOURCE: Nedarim 38b:7.
MODELING: Model only the stated Canaanite household workers versus animals under the benefit vow. The two animal subcases use different routes to value. -/

def blocked (p : Person) (animal : Prop) (kosher : Prop) := p=«rabbi-yehoshua-b-uzaa» ∧ ((animal ∧ kosher) ∨ (animal ∧ ¬kosher))

theorem statusImmaterial (animal : Prop) (kosher : Prop) : blocked «rabbi-yehoshua-b-uzaa» animal kosher ↔ blocked «rabbi-yehoshua-b-uzaa» animal (¬kosher) := by
  unfold blocked at *
  grind

theorem laborCase (service : Prop) (animal : Prop) (kosher : Prop) : (service ↔ ¬animal) → (¬blocked «rabbi-yehoshua-b-uzaa» animal kosher ↔ service) := by
  unfold blocked at *
  grind

end Talmud.FeedingDistinction
