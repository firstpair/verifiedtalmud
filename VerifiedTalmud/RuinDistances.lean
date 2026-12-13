import VerifiedTalmud.Catalog
/-! 61b:1. Shmuel’s report of the Sages. Measure from the same point in one direction with d cubits left to the city edge. -/
namespace Talmud.RuinDistances
open Catalog

def reach (p : Person) (present : Bool) (d : Nat) := if p = «shmuel-(amora)» ∧ present then d+2000 else 2000
theorem extra (d : Nat) : reach «shmuel-(amora)» true d - reach «shmuel-(amora)» false d = d := by simp [reach]
theorem inside (d : Nat) : reach «shmuel-(amora)» false d < d ↔ 2000 < d := by simp [reach]
theorem difference (x d : Nat) :
    (x ≤ reach «shmuel-(amora)» true d ∧ x > reach «shmuel-(amora)» false d) ↔ 2000 < x ∧ x ≤ d+2000 := by
  simp [reach]; omega

end Talmud.RuinDistances
