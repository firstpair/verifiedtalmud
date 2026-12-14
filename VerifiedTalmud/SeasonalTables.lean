import VerifiedTalmud.Catalog

namespace Talmud.SeasonalTables
open Catalog

/- SOURCE: Avodah Zarah 11a:6.
MODELING: Read the homily as constant presence at each named table. Count table-season observations, recording each listed item once per observation. No identification of a particular emperor beyond the passage. -/

def table (who : Person) (w r l c d : Nat) := (who=«antoninus1» ∨ who=rabi) ∧ w+r=l ∧ w+r=c ∧ w+r=d

theorem combinedSightings (warm : Nat) (rain : Nat) (lettuce : Nat) (cucumber : Nat) (radish : Nat) : table «antoninus1» warm rain lettuce cucumber radish → lettuce+cucumber+radish=3*(warm+rain) := by
  unfold table at *
  grind

theorem seasonReconstruction (warm : Nat) (rain : Nat) (lettuce : Nat) (cucumber : Nat) (radish : Nat) : table «antoninus1» warm rain lettuce cucumber radish → ∀ r l c d : Nat, table rabi warm r l c d → l+c+d=lettuce+cucumber+radish → r=rain := by
  unfold table at *
  grind

end Talmud.SeasonalTables
