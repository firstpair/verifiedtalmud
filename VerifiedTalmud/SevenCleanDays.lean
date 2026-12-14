import VerifiedTalmud.Catalog

namespace Talmud.SevenCleanDays
open Catalog

/- SOURCE: Niddah 37b:4–5.
MODELING: In a proposed seven-day sequence count days bearing each of the two disqualifying features separately. Compare Abaye’s suggested gloss with the reply. -/

def suggested (p : Person) (birthDays : Nat) := p=abaye ∧ birthDays=0

def reply (bloodDays : Nat) := bloodDays=0

theorem disputedInclusion (birthDays : Nat) (bloodDays : Nat) : reply bloodDays ∧ ¬suggested abaye birthDays ↔ bloodDays=0 ∧ 0<birthDays := by
  unfold suggested reply at *
  grind

theorem nestedObservation (birthDays : Nat) (bloodDays : Nat) : birthDays≤bloodDays → reply bloodDays → suggested abaye birthDays := by
  unfold suggested reply at *
  grind

end Talmud.SevenCleanDays
