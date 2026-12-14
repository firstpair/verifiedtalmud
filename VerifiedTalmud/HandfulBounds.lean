import VerifiedTalmud.Catalog

namespace Talmud.HandfulBounds
open Catalog

/- SOURCE: Menachot 11a:8–10.
MODELING: Represent the two verbal constraints on the handful in Rav’s reported setting by an upper capacity and a fullness lower bound in integral units. -/

def measure (a : Person) (q c : Nat) := a=rav ∧ q≤c ∧ c≤q

theorem uniqueQuantity (portion : Nat) (capacity : Nat) : measure rav portion capacity → ∀ n : Nat, measure rav n capacity → n=portion := by
  unfold measure at *
  grind

theorem independentConstraints (capacity : Nat) : 0<capacity → capacity-1≤capacity ∧ ¬measure rav (capacity-1) capacity ∧ capacity≤capacity+1 ∧ ¬measure rav (capacity+1) capacity := by
  unfold measure at *
  grind

end Talmud.HandfulBounds
