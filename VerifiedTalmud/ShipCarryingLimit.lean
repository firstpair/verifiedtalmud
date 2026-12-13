import VerifiedTalmud.Catalog

namespace Talmud.ShipCarryingLimit
open Catalog

/- SOURCE: Eruvin 90a:11.
MODELING: Take the ship as one straight extent in whole cubits and measure travel within it. Shmuel adds the four-cubit ceiling to Rav’s vessel limit. -/

def full (p : Person) (distance : Nat) (span : Nat) := p=rav ∧ distance≤span

def restricted (p : Person) (distance : Nat) (span : Nat) := p=«shmuel-(amora)» ∧ distance≤span ∧ distance≤4

theorem disputedInterval (distance : Nat) (span : Nat) : full rav distance span ∧ ¬restricted «shmuel-(amora)» distance span ↔ 4<distance ∧ distance≤span := by
  unfold full restricted at *
  grind

theorem minimalWitness (distance : Nat) (span : Nat) : ¬(full rav distance span ↔ restricted «shmuel-(amora)» distance span) → full rav 5 span ∧ ¬restricted «shmuel-(amora)» 5 span := by
  unfold full restricted at *
  grind

end Talmud.ShipCarryingLimit
