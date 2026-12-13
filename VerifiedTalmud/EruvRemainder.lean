import VerifiedTalmud.Catalog

namespace Talmud.EruvRemainder
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 7:9:1.
MODELING: Keep the initial measure as a positive integer parameter. Interpret any remainder as strictly positive, measured in the same units. The results apply to quantity alone. -/

def qualifies (p : Person) (initial : Bool) (threshold quantity : Nat) :=
  p = «rabbi-yose-b-chalafta» ∧ (if initial then threshold ≤ quantity else 0 < quantity)

theorem difference (m q : Nat) :
    (qualifies «rabbi-yose-b-chalafta» false m q ∧
      ¬qualifies «rabbi-yose-b-chalafta» true m q) ↔ 0 < q ∧ q < m := by
  simp [qualifies]

theorem lost (m q loss : Nat) (a : qualifies «rabbi-yose-b-chalafta» true m q) :
    (qualifies «rabbi-yose-b-chalafta» false m (q-loss) ∧
      ¬ qualifies «rabbi-yose-b-chalafta» true m (q-loss))
    ↔ q-m < loss ∧ loss < q := by
  rw [difference]
  simp [qualifies] at a
  omega

theorem equivalent (m : Nat) (h : 0 < m) :
    (∀ q, qualifies «rabbi-yose-b-chalafta» true m q ↔
       qualifies «rabbi-yose-b-chalafta» false m q) ↔ m = 1 := by
  simp [qualifies]
  constructor
  · intro k
    have := k 1
    omega
  · rintro rfl q
    omega

end Talmud.EruvRemainder
