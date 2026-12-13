import VerifiedTalmud.Catalog

namespace Talmud.TwoCoastalAccounts
open Catalog

/- SOURCE: Shabbat 134a:15–16.
MODELING: Count only the six children described in Rabbi Natan's two narratives. Separate earlier outcomes from the two later survivors. No medical or causal inference follows from this comparison. -/

def recorded (p : Person) (firstLosses : Nat) (secondLosses : Nat) (total : Nat) (survived : Nat) := p=«rabbi-natan-habavli» ∧ firstLosses=2 ∧ secondLosses=2 ∧ total=firstLosses+1+secondLosses+1 ∧ survived+firstLosses+secondLosses=total

theorem pooledOutcomes (firstLosses : Nat) (secondLosses : Nat) (total : Nat) (survived : Nat) : recorded «rabbi-natan-habavli» firstLosses secondLosses total survived → total=3*survived ∧ survived=2 := by
  unfold recorded at *
  grind

theorem selectionEffect (firstLosses : Nat) (secondLosses : Nat) (total : Nat) (survived : Nat) : recorded «rabbi-natan-habavli» firstLosses secondLosses total survived → survived=total-(firstLosses+secondLosses) ∧ 2*survived<total := by
  unfold recorded at *
  grind

end Talmud.TwoCoastalAccounts
