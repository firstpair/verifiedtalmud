import VerifiedTalmud.Catalog

namespace Talmud.DetachedAnalogy
open Catalog

/- SOURCE: Keritot 15a:28.
MODELING: Akiva asks about the animal. The interlocutors report only the human precedent. Keep transfer as an additional conditional premise. -/

def reply (p : Person) (humanPure : Prop) (animalPure : Prop) (transfer : Prop) := p=Person.akiva ∧ humanPure ∧ (transfer → (animalPure ↔ humanPure))

theorem whatAContraryOutcomeCosts (humanPure : Prop) (animalPure : Prop) (transfer : Prop) : reply Person.akiva humanPure animalPure transfer → ¬animalPure → ¬transfer := by
  unfold reply at *
  grind

theorem underdetermination (humanPure : Prop) (transfer : Prop) : reply Person.akiva humanPure True transfer ∧ reply Person.akiva humanPure False transfer ↔ humanPure ∧ ¬transfer := by
  unfold reply at *
  grind

end Talmud.DetachedAnalogy
