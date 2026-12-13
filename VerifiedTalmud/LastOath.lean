import VerifiedTalmud.Catalog

namespace Talmud.LastOath
open Catalog
set_option autoImplicit false

/- Ranks 1 through 4 in the strict priority case. -/
def swears (p : Person) (rank : Nat) :=
  1 ≤ rank ∧ rank ≤ 4 ∧ (rank < 4 ∨ p = «rabbi-shimon-b-nannas»)

theorem additional (r : Nat) :
    swears «rabbi-shimon-b-nannas» r ∧ ¬(1 ≤ r ∧ r < 4) ↔ r = 4 := by
  simp [swears]
  omega

theorem prefix_test (r : Nat) (h : r ≤ 4) :
    (∀ i, i ≤ r → (swears «rabbi-shimon-b-nannas» i ↔ 1 ≤ i ∧ i < 4)) ↔ r < 4 := by
  constructor
  · intro a
    have k := a 4
    simp [swears] at k
    omega
  · intro a i g
    simp [swears]
    omega

end Talmud.LastOath
