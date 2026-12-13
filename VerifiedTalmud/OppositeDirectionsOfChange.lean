import VerifiedTalmud.Catalog

namespace Talmud.OppositeDirectionsOfChange
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:3:6.
MODELING: Interpret adding a leniency and adding a stringency as differences from the respective baseline readings of the fig rule. Do not assign particular dates beyond the passage. -/

def lenient (p : Person) (permission : Prop) (earlierReading : Prop) := p=«rabbi-elazar-b-pedat» ∧ permission ∧ ¬earlierReading

def strict (p : Person) (permission : Prop) (laterReading : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬permission ∧ laterReading

theorem noCommonWitness (permission : Prop) (earlierReading : Prop) (laterReading : Prop) : ¬(lenient «rabbi-elazar-b-pedat» permission earlierReading ∧ strict «rabbi-yochanan-b-napacha» permission laterReading) := by
  unfold lenient strict at *
  grind

theorem locatingDisagreement (permission : Prop) (earlierReading : Prop) (laterReading : Prop) : ¬earlierReading → laterReading → (lenient «rabbi-elazar-b-pedat» permission earlierReading ↔ ¬strict «rabbi-yochanan-b-napacha» permission laterReading) := by
  unfold lenient strict at *
  grind

end Talmud.OppositeDirectionsOfChange
