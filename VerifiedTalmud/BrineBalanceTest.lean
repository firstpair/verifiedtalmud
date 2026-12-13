import VerifiedTalmud.Catalog

namespace Talmud.BrineBalanceTest
open Catalog

/- SOURCE: Bekhorot 23b:6–7.
MODELING: Rav Nahman's report is tested against two possible rules for a tie. Count water before and after the addition in equal units. -/

def halfMix (p : Person) (brine : Nat) (water : Nat) := p=«rav-nachman-b-yaakov» ∧ water=brine

def strict (brine : Nat) (water : Nat) (added : Nat) := brine<water+added

def inclusive (brine : Nat) (water : Nat) (added : Nat) := brine≤water+added

theorem arbitraryAddition (brine : Nat) (water : Nat) (added : Nat) : halfMix «rav-nachman-b-yaakov» brine water → (strict brine water added ↔ 0<added) := by
  unfold halfMix strict at *
  grind

theorem oneStepDiagnostic (brine : Nat) (water : Nat) : strict brine water 1 → ¬strict brine water 0 → halfMix «rav-nachman-b-yaakov» brine water ∧ inclusive brine water 0 := by
  unfold halfMix strict inclusive at *
  grind

end Talmud.BrineBalanceTest
