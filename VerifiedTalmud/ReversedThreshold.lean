import VerifiedTalmud.Catalog

namespace Talmud.ReversedThreshold
open Catalog
set_option autoImplicit false

/- Preserve the two different initial states: no existing vow
   versus a full vow. Interpolate the one/all tests by counts. -/
def outcomes (p : Person) (total n : Nat) (start retained : Prop) :=
  p = «shimon-bar-yochai» ∧ (start ↔ n = total) ∧ (retained ↔ n ≠ total)

theorem opposite (k n : Nat) (s r : Prop)
    (h : outcomes «shimon-bar-yochai» k n s r) :
    (s ↔ ¬r) ∧ (r ↔ ¬s) := by
  unfold outcomes at h
  grind

theorem disagreement (k n : Nat) (s r : Prop)
    (h : outcomes «shimon-bar-yochai» k n s r) (valid : n ≤ k) (positive : 0 < k) :
    (¬(s ↔ 0 < n) ∧ ¬(r ↔ n = 0)) ↔ 0 < n ∧ n < k := by
  rw [h.2.1,h.2.2]
  omega

theorem separating_count (k : Nat) :
    (∃ n, 0 < n ∧ n < k ∧ outcomes «shimon-bar-yochai» k n False True) ↔ 2 ≤ k := by
  constructor
  · rintro ⟨n,lo,hi,_⟩
    omega
  · intro h
    refine ⟨1,by decide,by omega,rfl,?_⟩
    simp
    omega

end Talmud.ReversedThreshold
