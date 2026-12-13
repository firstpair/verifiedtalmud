import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:4:5. Rabbi Meir gives thirty days and the Sages require immediacy when the facts are unspecified.
MODEL: Use elapsed whole days with immediate at zero and thirty included. Model the prior claim window only, excluding any inference to lineage.
-/
namespace Talmud.ClaimPresumption
open Catalog

def test (v : Person) (elapsed : Nat) (known abstained : Prop) := elapsed=0 ∨ (known ∧ abstained) ∨ (¬known ∧ v=«rabbi-meir» ∧ elapsed≤30)

theorem difference (n : Nat) (k a : Prop) :
    (test «rabbi-meir» n k a ∧ ¬(n=0 ∨ k ∧ a)) ↔ ¬k ∧ 1≤n ∧ n≤30 := by
  simp [test] at * <;> grind

theorem late (n : Nat) (k a : Prop) (h : n>30) :
    test «rabbi-meir» n k a ↔ k ∧ a := by
  simp [test] at * <;> grind

end Talmud.ClaimPresumption
