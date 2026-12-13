import VerifiedTalmud.Catalog

namespace Talmud.RegularContainers
open Catalog

/- SOURCE: Berakhot 25b:25.
MODELING: Abaye groups regular containers as one layer. For a positive number of regular cases, count additional nonregular layers separately. No claim about mixed arrangements beyond this test. -/

def effective (p : Person) (regular : Nat) (other : Nat) := p=abaye ∧ regular>0 ∧ other+1≥2

theorem countingError (regular : Nat) (other : Nat) : regular>0 → (regular+other≥2 ∧ ¬effective abaye regular other ↔ regular≥2 ∧ other=0) := by
  unfold effective at *
  grind

theorem irrelevantDuplication (regular : Nat) (other : Nat) : regular>0 → (effective abaye regular other ↔ effective abaye (regular+1) other) := by
  unfold effective at *
  grind

end Talmud.RegularContainers
