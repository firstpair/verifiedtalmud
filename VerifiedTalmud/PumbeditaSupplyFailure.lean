import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 110a:1. Abaye considers a further explanation after thirteen local failures and one loss elsewhere.
MODEL: Test whether these finite opportunities already account for the lack of any candidate. Count local disqualifications and the one lost outside candidate separately. This is narrative bookkeeping only, without medical or causal inference.
-/
namespace Talmud.PumbeditaSupplyFailure
open Catalog

def test (v : Person) (l m : Nat) := v=«abaye» ∧ (l≤13 ∧ m≤1 ∧ (13-l)+(1-m)=0)

theorem criterion (l m : Nat) :
    test «abaye» l m ↔ l=13 ∧ m=1 := by
  simp [test] at * <;> grind

theorem boundary (l m x y : Nat) (h : test «abaye» l m) (q : x≤l) (p : y≤m) :
    13-(l-x)+(1-(m-y))=x+y ∧ (test «abaye» (l-x) (m-y) ↔ x+y=0) := by
  simp [test] at * <;> grind

end Talmud.PumbeditaSupplyFailure
