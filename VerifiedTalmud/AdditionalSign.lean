import VerifiedTalmud.Catalog

namespace Talmud.AdditionalSign
open Catalog

/- SOURCE: Yoma 83b:18.
MODELING: Count only the variants in the ancient list, not a diagnostic standard. Extra means the optional clause is counted as one unit. -/

def common (shared : Nat) := shared≤5

def total (n : Nat) (b : Bool) := n + (if b then 1 else 0)

theorem witnessToExpansion (shared : Nat) : common shared → total shared false<total 5 true := by
  unfold common total
  simp
  omega

theorem reconstruction (shared : Nat) (b : Bool) : shared≤5 → total shared b=6 → shared=5 ∧ b=true := by
  cases b <;> simp [total] <;> omega

end Talmud.AdditionalSign
