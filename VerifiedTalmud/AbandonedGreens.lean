import VerifiedTalmud.Catalog

namespace Talmud.AbandonedGreens
open Catalog

/- SOURCE: Jerusalem Talmud Demai 3:2:2.
MODELING: Compare only the two conditions for completed abandonment invoked in the discussion. Model relinquishment and a later acquisition at specified ticks, without inferring the separate tithe outcome from these times. -/

def complete (p : Person) (release acquisition t : Nat) :=
  release ≤ t ∧ (p = «rabbi-yose-b-chalafta» → acquisition ≤ t)

theorem difference (r a t : Nat) :
    (complete «rabbi-meir» r a t ∧ ¬complete «rabbi-yose-b-chalafta» r a t)
      ↔ r ≤ t ∧ t < a := by
  have h : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [complete,h]
  <;> omega

theorem size (r a k : Nat) (h : r ≤ a) :
    (complete «rabbi-meir» r a (r+k) ∧ ¬complete «rabbi-yose-b-chalafta» r a (r+k))
    ↔ k < a-r := by
  rw [difference]
  omega

theorem indistinguishable (r a : Nat) (h : r ≤ a) :
    (∀ t, complete «rabbi-meir» r a t ↔ complete «rabbi-yose-b-chalafta» r a t)
      ↔ r = a := by
  have k : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  constructor
  · intro p
    have := p r
    simp [complete,k] at this
    omega
  · rintro rfl t
    simp [complete,k]

end Talmud.AbandonedGreens
