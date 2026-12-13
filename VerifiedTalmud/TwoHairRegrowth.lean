import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:3:5. Rabbi Shimon ben Yehuda transmits the two-hair obstruction and invalidation parallel.
MODEL: Model the proposed equivalence of the two numerical thresholds. In the one-third case assume exact thirds and that regrown hairs would remain if only the original remainder were addressed. Do not decide the pending procedural question.
-/
namespace Talmud.TwoHairRegrowth
open Catalog

def test (v w : Person) (n : Nat) := v=«rabbi-shimon-b-yehudah» ∧ w=«shimon-bar-yochai» ∧ (2≤n)

theorem criterion (n : Nat) :
    test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» (3*n) ∧ ¬test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» n ↔ n=1 := by
  simp [test,«rabbi-shimon-b-yehudah»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (n k : Nat)  :
    ¬test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» (n-k) ↔ n≤k+1 := by
  simp [test,«rabbi-shimon-b-yehudah»,«shimon-bar-yochai»] at * <;> grind

end Talmud.TwoHairRegrowth
