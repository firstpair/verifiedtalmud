import VerifiedTalmud.Catalog

namespace Talmud.SignSets
open Catalog

/- SOURCE: Chagigah 3b:12–14.
MODELING: Formal comparison of historical legal tests only. Count distinct eligible signs occurring together in an episode under the discussion’s qualification. This is not a diagnostic rule. -/

def threshold (p : Person) (k : Nat) :=
  (p = «rav-huna» ∧ k = 3) ∨ (p = «rabbi-yochanan-b-napacha» ∧ 1 ≤ k)

theorem gap (k : Nat) (h : k ≤ 3) :
    (threshold «rabbi-yochanan-b-napacha» k ∧ ¬ threshold «rav-huna» k) ↔
    k = 1 ∨ k = 2 := by
  have n : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [threshold,n,Ne.symm n]
  <;> omega

theorem pooling (a b : Nat) (x : 0 < a) (y : 0 < b) (z : a+b=3) :
    threshold «rav-huna» (a+b) ∧ ¬ threshold «rav-huna» a ∧ ¬ threshold «rav-huna» b := by
  have n : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [threshold,n]
  <;> omega

end Talmud.SignSets
