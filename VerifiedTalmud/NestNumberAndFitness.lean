import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 141a:3-4. Rava responds to the suggested reversal of the numerical and fitness readings.
MODEL: Compare a homogeneous nonempty nest meeting the dependency and viability conditions with a proposed plural-only threshold. Ignore unrelated conditions.
-/
namespace Talmud.NestNumberAndFitness
open Catalog

def test (v : Person) (f s : Prop) (n : Nat) := v=«rava» ∧ (((s ∧ 2≤n) ∨ (¬s ∧ f ∧ 0<n)))

theorem criterion (f : Prop) (n : Nat) :
    test «rava» f False n ∧ ¬test «rava» f True n ↔ f ∧ n=1 := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) (n : Nat) :
    test «rava» f True n ∧ ¬test «rava» f False n ↔ ¬f ∧ 2≤n := by
  simp [test] at * <;> grind

end Talmud.NestNumberAndFitness
