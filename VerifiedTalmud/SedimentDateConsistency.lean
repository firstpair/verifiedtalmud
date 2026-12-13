import VerifiedTalmud.Catalog

namespace Talmud.SedimentDateConsistency
open Catalog

/- SOURCE: Bava Metzia 60a:10.
MODELING: Model the two dates in Rav Yehuda's reading by equality of day labels. The dates identify the paired batches in this example, not arbitrary substitutions between wines. -/

def compatible (p : Person) (wineDay : Nat) (leesDay : Nat) := p=«rav-yehudah-b-yechezkel» ∧ wineDay=leesDay

theorem noCommonSediment (wineDay : Nat) (leesDay : Nat) (secondDay : Nat) : compatible «rav-yehudah-b-yechezkel» wineDay leesDay → wineDay≠secondDay → ¬compatible «rav-yehudah-b-yechezkel» secondDay leesDay := by
  unfold compatible at *
  grind

theorem swapCriterion (wineDay : Nat) (leesDay : Nat) (secondDay : Nat) : compatible «rav-yehudah-b-yechezkel» wineDay leesDay → ∀ d : Nat, compatible «rav-yehudah-b-yechezkel» secondDay d → (compatible «rav-yehudah-b-yechezkel» wineDay d ∧ compatible «rav-yehudah-b-yechezkel» secondDay leesDay ↔ wineDay=secondDay) := by
  unfold compatible at *
  grind

end Talmud.SedimentDateConsistency
