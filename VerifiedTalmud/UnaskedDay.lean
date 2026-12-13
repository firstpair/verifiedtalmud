import VerifiedTalmud.Catalog

namespace Talmud.UnaskedDay
open Catalog

/- SOURCE: Niddah 68b:11–13.
MODELING: Separate the actual answers of Yose and Shimon from Rabbi’s unasked first-day extrapolation. Model report coverage only. -/

def covers (p : Person) (n : Nat) := ((p=«rabbi-yose-b-chalafta» ∨ p=«shimon-bar-yochai») ∧ 2≤n ∧ n≤7) ∨ (p=rabi ∧ 1≤n ∧ n≤7)

theorem gap (n : Nat) : covers rabi n ∧ ¬covers «rabbi-yose-b-chalafta» n ↔ n=1 := by
  have a : rabi ≠ «rabbi-yose-b-chalafta» := by decide
  have b : rabi ≠ «shimon-bar-yochai» := by decide
  unfold covers; grind

theorem common (n : Nat) : covers «rabbi-yose-b-chalafta» n ∧ covers «shimon-bar-yochai» n ↔ 2≤n ∧ n≤7 := by
  have a : rabi ≠ «rabbi-yose-b-chalafta» := by decide
  have b : rabi ≠ «shimon-bar-yochai» := by decide
  unfold covers; grind

end Talmud.UnaskedDay
