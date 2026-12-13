import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 99b:19. Rava cites the categorical denial of scholarly benefit by the household of Binyamin the physician.
MODEL: Test the universal negative across earlier and later observations. Do not attribute the household’s view to the physician or infer a verdict on individuals.
-/
namespace Talmud.DenialOfBenefit
open Catalog

def test (v : Person) (earlier later : Nat) := v=«rava» ∧ earlier+later=0

theorem criterion (a b c d : Nat) :
    test «rava» (a+c) (b+d) ↔ test «rava» a b ∧ test «rava» c d := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) (h : k≤a) :
    test «rava» (a-k) (b+k) ↔ test «rava» a b := by
  simp [test] at * <;> grind

end Talmud.DenialOfBenefit
