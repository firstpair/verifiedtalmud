import VerifiedTalmud.Catalog

namespace Talmud.OilMajority
open Catalog

/- SOURCE: Avodah Zarah 36a:10–11.
MODELING: Use strict simple majorities. Distinguish actual spread in Mesharshiya’s explanation from the capacity to comply required by the cited teaching. Compare them only under a stated assumption that actual adopters can comply. -/

def spread (p : Person) (n adopted : Nat) :=
  p = «rav-mesharshiya» ∧ n < 2*adopted

theorem firstMajority (n a : Nat) :
    spread «rav-mesharshiya» n a ↔ n / 2 + 1 ≤ a := by
  simp [spread]
  <;> omega

theorem canWithoutDid (n a c : Nat) (h : a ≤ c) :
    (¬spread «rav-mesharshiya» n a ∧ n < 2*c) ↔
      a ≤ n/2 ∧ n/2 < c ∧ a < c := by
  simp [spread]
  <;> omega

theorem additional (n a k : Nat) :
    spread «rav-mesharshiya» n (a+k) ↔ n/2+1-a ≤ k := by
  rw [firstMajority]
  omega

theorem separation (n : Nat) (pos : n > 0) :
    ∃ a c, a ≤ c ∧ c ≤ n ∧ ¬spread «rav-mesharshiya» n a ∧ n < 2*c := by
  exact ⟨n/2,n,by simp [spread]; omega⟩

end Talmud.OilMajority
