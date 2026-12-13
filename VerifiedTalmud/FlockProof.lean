import VerifiedTalmud.Catalog

namespace Talmud.FlockProof
open Catalog
set_option autoImplicit false

/-! SOURCE test flock size only. Keep schools collective. -/
def middle (p : Person) (n : Nat) := p = «rabbi-yose-b-chalafta» ∧ 4 ≤ n

theorem lower_difference (n : Nat) :
    (2 ≤ n ∧ ¬middle «rabbi-yose-b-chalafta» n) ↔ n = 2 ∨ n = 3 := by
  simp [middle]
  omega

theorem upper_difference (n : Nat) :
    (middle «rabbi-yose-b-chalafta» n ∧ n < 5) ↔ n = 4 := by
  simp [middle]
  omega

theorem test_pair (a b : Nat) :
    ((2 ≤ a ∧ ¬middle «rabbi-yose-b-chalafta» a) ∧
      (middle «rabbi-yose-b-chalafta» b ∧ b < 5)) ↔
      (a = 2 ∨ a = 3) ∧ b = 4 := by
  rw [lower_difference,upper_difference]

end Talmud.FlockProof
