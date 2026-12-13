import VerifiedTalmud.Catalog

namespace Talmud.NewYearFoods
open Catalog

/- SOURCE: Keritot 6a:2.
MODELING: Abaye’s five listed kinds. Test coverage of the list, counting servings by kind and separating repetitions, not making all five mandatory. -/

def record (p : Person) (offered : Nat) (distinctKinds : Nat) (duplicates : Nat) := p=abaye ∧ offered=distinctKinds+duplicates ∧ distinctKinds≤5

theorem coverageCriterion (offered : Nat) (distinctKinds : Nat) (duplicates : Nat) : record abaye offered distinctKinds duplicates → (distinctKinds=5 ↔ offered=duplicates+5) := by
  unfold record at *
  grind

theorem minimalMenu (offered : Nat) (distinctKinds : Nat) (duplicates : Nat) : record abaye offered distinctKinds duplicates → offered=5 → (distinctKinds<5 ↔ duplicates>0) := by
  unfold record at *
  grind

end Talmud.NewYearFoods
