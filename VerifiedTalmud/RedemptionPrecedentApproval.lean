import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 45a:13-16. Abaye questions whether the private payment of thirteen thousand had the Sages’ approval.
MODEL: Model the incident as evidence against a universal ceiling only if approved and actually above the benchmark. No historical benchmark or final rationale is assumed.
-/
namespace Talmud.RedemptionPrecedentApproval
open Catalog

def test (v : Person) (a : Prop) (x : Nat) := v=«abaye» ∧ (a ∧ x<13000)

theorem criterion (x : Nat) :
    test «abaye» True x ∧ ¬test «abaye» False x ↔ x<13000 := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) (x k : Nat) (h : test «abaye» a x) :
    ¬test «abaye» a (x+k) ↔ 13000-x≤k := by
  simp [test] at * <;> grind

end Talmud.RedemptionPrecedentApproval
