import VerifiedTalmud.Catalog

namespace Talmud.SwarmChoice
open Catalog

/- SOURCE: Bava Batra 80a:4–5.
MODELING: Compare buyer allocations through the fifth swarm only, counting the fourth as the first take after the three consecutive swarms under the baraita. -/

def receives (p : Person) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (n=1 ∨ n=3 ∨ n=5)

theorem common (n : Nat) : receives «rabbi-yochanan-b-napacha» n ∧ (1≤n ∧ n≤4) ↔ n=1 ∨ n=3 := by
  unfold receives at *
  grind

theorem last (n : Nat) : receives «rabbi-yochanan-b-napacha» n ∧ ¬(1≤n ∧ n≤4) ↔ n=5 := by
  unfold receives at *
  grind

end Talmud.SwarmChoice
