import VerifiedTalmud.Catalog

namespace Talmud.MultipleClaimants
open Catalog

/- SOURCE: Shevuot 36b:11.
MODELING: Count individually sworn claimants among the five. Last records a final oath formula, assumed present whenever all five are individually sworn. Compare necessary conditions only. -/

def closing (p : Person) (lastFlag : Nat) := p=Person.eliezer ∧ lastFlag=1

def eachCase (p : Person) (separate : Nat) := p=«shimon-bar-yochai» ∧ separate=5

theorem strongerCondition (separate : Nat) (lastFlag : Nat) : (separate=5 → lastFlag=1) → eachCase «shimon-bar-yochai» separate → closing Person.eliezer lastFlag := by
  unfold closing eachCase at *
  grind

theorem missingClaimants (separate : Nat) (lastFlag : Nat) : separate≤5 → (closing Person.eliezer lastFlag ∧ ¬eachCase «shimon-bar-yochai» separate ↔ lastFlag=1 ∧ 0<5-separate) := by
  unfold closing eachCase at *
  grind

end Talmud.MultipleClaimants
