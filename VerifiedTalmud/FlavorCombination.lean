import VerifiedTalmud.Catalog

namespace Talmud.FlavorCombination
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:1:18.
MODELING: Operationalize taste contribution as additive units at a common threshold. Compare Meir’s combination with Shimon’s separate assessment. The numerical scale is illustrative. -/

def combined (p : Person) (first : Nat) (second : Nat) (threshold : Nat) := p=«rabbi-meir» ∧ threshold≤first+second

def separate (p : Person) (first : Nat) (second : Nat) (threshold : Nat) := p=«shimon-bar-yochai» ∧ (threshold≤first ∨ threshold≤second)

theorem criticalQuantity (first : Nat) (second : Nat) (threshold : Nat) : first<threshold → (combined «rabbi-meir» first second threshold ∧ ¬separate «shimon-bar-yochai» first second threshold ↔ threshold-first≤second ∧ second<threshold) := by
  unfold combined separate at *
  grind

theorem noReverse (first : Nat) (second : Nat) (threshold : Nat) : separate «shimon-bar-yochai» first second threshold → combined «rabbi-meir» first second threshold := by
  unfold combined separate at *
  grind

end Talmud.FlavorCombination
