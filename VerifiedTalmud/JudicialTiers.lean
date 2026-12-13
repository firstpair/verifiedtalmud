import VerifiedTalmud.Catalog

namespace Talmud.JudicialTiers
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:4:5.
MODELING: Assume complete blocks and count each appointment at each level once. The additive tally of offices need not identify distinct officeholders. -/

def tiers (population : Nat) (kilo : Nat) (hundred : Nat) (fifty : Nat) (tens : Nat) := population=1000*kilo ∧ population=100*hundred ∧ population=50*fifty ∧ population=10*tens

theorem scaleInvariant (population : Nat) (kilo : Nat) (hundred : Nat) (fifty : Nat) (tens : Nat) : tiers population kilo hundred fifty tens → kilo+hundred+fifty+tens=131*kilo := by
  unfold tiers at *
  grind

theorem recoveringTheCensus (population : Nat) (kilo : Nat) (hundred : Nat) (fifty : Nat) (tens : Nat) : tiers population kilo hundred fifty tens → kilo+hundred+fifty+tens=78600 → population=600000 ∧ kilo=600 ∧ hundred=6000 ∧ fifty=12000 ∧ tens=60000 := by
  unfold tiers at *
  grind

end Talmud.JudicialTiers
