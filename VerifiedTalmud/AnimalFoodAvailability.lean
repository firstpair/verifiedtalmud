import VerifiedTalmud.Catalog

namespace Talmud.AnimalFoodAvailability
open Catalog

/- SOURCE: Shabbat 128a:4–5.
MODELING: Model the reply for Rabban Shimon ben Gamliel that common consumers matter for the animal-food rationale. Allow an independent ordinary use. -/

def qualified (p : Person) (edible : Prop) (common : Prop) (alternative : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (alternative ∨ (edible ∧ common))

def loose (edible : Prop) (alternative : Prop) := alternative ∨ edible

theorem limitOfTheAnalogy (edible : Prop) (common : Prop) (alternative : Prop) : loose edible alternative ∧ ¬qualified «rabban-shimon-b-gamliel-(ii)» edible common alternative ↔ edible ∧ ¬common ∧ ¬alternative := by
  unfold qualified loose at *
  grind

theorem inferringACommonConsumer (edible : Prop) (common : Prop) (alternative : Prop) : ¬alternative → (qualified «rabban-shimon-b-gamliel-(ii)» edible common alternative ↔ edible ∧ common) := by
  unfold qualified at *
  grind

end Talmud.AnimalFoodAvailability
