import VerifiedTalmud.Catalog

namespace Talmud.CampLimit
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 5:4:3.
MODELING: Compare Carsana’s report of the twelve-mil boundary with the questioned two and four thousand cubits. Leave the conversion symbolic. No inference about practical permission. -/

def greater (p : Person) (rate distance : Nat) := p=«rebbi-simeon-b-carsana» ∧ distance<12*rate

theorem both (r : Nat) : greater «rebbi-simeon-b-carsana» r 2000 ∧ greater «rebbi-simeon-b-carsana» r 4000 ↔ 334≤r := by
  unfold greater at *
  grind

theorem gap (r : Nat) : greater «rebbi-simeon-b-carsana» r 2000 ∧ ¬greater «rebbi-simeon-b-carsana» r 4000 ↔ 167≤r ∧ r≤333 := by
  unfold greater at *
  grind

end Talmud.CampLimit
