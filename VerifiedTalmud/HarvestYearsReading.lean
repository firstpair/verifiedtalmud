import VerifiedTalmud.Catalog

namespace Talmud.HarvestYearsReading
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 3:2:2.
MODELING: Compare Samuel’s harvest count with Rav’s complete years. Take a single crop and explicitly allow at most one extra harvest from a partial year. -/

def cycles (p : Person) (harvests : Nat) := p=«shmuel-(amora)» ∧ harvests≥3

def elapsed (p : Person) (years : Nat) := p=rav ∧ years≥3

theorem earliestDivergence (years : Nat) (harvests : Nat) : harvests≤years+1 → (cycles «shmuel-(amora)» harvests ∧ ¬elapsed rav years ↔ years=2 ∧ harvests=3) := by
  unfold cycles elapsed at *
  grind

theorem missedSeason (years : Nat) (harvests : Nat) : elapsed rav years → ¬cycles «shmuel-(amora)» harvests → harvests<years := by
  unfold cycles elapsed at *
  grind

end Talmud.HarvestYearsReading
