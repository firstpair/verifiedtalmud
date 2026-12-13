import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 42a:8. Rav Giddel reports Rav on appointing a guardian for partition with a disadvantage accepted for a benefit.
MODEL: As an illustration only, assess intended benefit and local cost in common units and require a positive net advantage. This is not a textual valuation formula.
-/
namespace Talmud.OrphanPartitionBenefit
open Catalog

def test (v w : Person) (g l : Nat) := v=«rav-giddel» ∧ w=«rav» ∧ (g>l)

theorem criterion (g l k : Nat) (q : test «rav-giddel» «rav» g l) :
    test «rav-giddel» «rav» g (l+k) ↔ k<g-l := by
  simp [test,«rav-giddel»,«rav»] at * <;> grind

theorem boundary (g l x y : Nat) (q : test «rav-giddel» «rav» g l) (h : test «rav-giddel» «rav» x y) :
    test «rav-giddel» «rav» (g+x) (l+y) ∧ (g+x)-(l+y)=(g-l)+(x-y) := by
  simp [test,«rav-giddel»,«rav»] at * <;> grind

end Talmud.OrphanPartitionBenefit
