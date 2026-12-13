import VerifiedTalmud.Catalog

namespace Talmud.SixExpressions
open Catalog

/- SOURCE: Ketubot 29b:6.
MODELING: Use one occurrence for Abaye and one for the verbal analogy, apart from two basic meanings. Treat each additional inclusion as consuming one. -/

def budget (p : Person) (total : Nat) (basic : Nat) (abayeUse : Nat) (analogy : Nat) (free : Nat) := p=abaye ∧ total=6 ∧ basic=2 ∧ abayeUse=1 ∧ analogy=1 ∧ total=basic+abayeUse+analogy+free

theorem residualCapacity (total : Nat) (basic : Nat) (abayeUse : Nat) (analogy : Nat) (free : Nat) : budget abaye total basic abayeUse analogy free → 2≤free ∧ free<3 := by
  unfold budget at *
  grind

theorem sensitivityToTheReservation (total : Nat) (basic : Nat) (abayeUse : Nat) (analogy : Nat) (free : Nat) : budget abaye total basic abayeUse analogy free → ∀ n : Nat, total=basic+abayeUse+(analogy+1)+n → n<2 := by
  unfold budget at *
  grind

end Talmud.SixExpressions
