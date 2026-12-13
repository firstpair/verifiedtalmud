import VerifiedTalmud.Catalog

namespace Talmud.RecoveredPractice
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 4:1:2.
MODELING: Use the account reported from Levi to reconcile ancient practice with later prophetic recovery of the same practice. Distinguish recovery from first establishment. -/

def recovery (p : Person) (original : Nat) (forgotten : Nat) (restored : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ original<forgotten ∧ forgotten<restored

theorem separateOrigins (original : Nat) (forgotten : Nat) (restored : Nat) : recovery «rebbi-yose-b-rebbu-abun» original forgotten restored → original+2≤restored ∧ restored≠original := by
  unfold recovery at *
  grind

theorem minimalInterval (original : Nat) (forgotten : Nat) (restored : Nat) : restored=original+2 → (recovery «rebbi-yose-b-rebbu-abun» original forgotten restored ↔ forgotten=original+1) := by
  unfold recovery at *
  grind

end Talmud.RecoveredPractice
