import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52a:24. Mar Zutra relays the question from Sura. The reply allows the two hairs in one follicle.
MODEL: Model two candidate sites and exactly two observed hairs. Compare a distinct-site requirement with the reported alternative for this issue alone.
-/
namespace Talmud.FollicleDistribution
open Catalog

def test (v : Person) (a b : Nat) (split : Prop) := v=«mar-zutra» ∧ a+b=2 ∧ (split → 0<a ∧ 0<b)

theorem criterion (a b : Nat) :
    test «mar-zutra» a b False ∧ ¬test «mar-zutra» a b True ↔ (a=2 ∧ b=0) ∨ (b=2 ∧ a=0) := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    test «mar-zutra» a b True ↔ a=b ∧ test «mar-zutra» a b False := by
  simp [test] at * <;> grind

end Talmud.FollicleDistribution
