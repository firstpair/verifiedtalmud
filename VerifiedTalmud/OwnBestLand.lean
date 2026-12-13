import VerifiedTalmud.Catalog

namespace Talmud.OwnBestLand
open Catalog

/- SOURCE: Bava Kamma 7b:14–18.
MODELING: Within Rabbi Akiva's payer-based appraisal compare the two candidate standards on an increasing quality scale. Assume the payer's maximum cannot exceed the general maximum. -/

def individual (p : Person) (parcel : Nat) (own : Nat) := p=Person.akiva ∧ own≤parcel

def general (parcel : Nat) (world : Nat) := world≤parcel

theorem practicalGap (parcel : Nat) (own : Nat) (world : Nat) : individual Person.akiva parcel own ∧ ¬general parcel world ↔ own≤parcel ∧ parcel<world := by
  unfold individual general at *
  grind

theorem uniformityCriterion (parcel : Nat) (own : Nat) (world : Nat) : own≤world → general own world → (individual Person.akiva parcel own ↔ general parcel world) := by
  unfold individual general at *
  grind

end Talmud.OwnBestLand
