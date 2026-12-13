import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 84a:21. Rava recalls five heads and Abaye limits the donkey case to damage.
MODEL: Compare a full sum with damage alone, allowing any nonnegative amounts for the four extras.
-/
namespace Talmud.AnimalDamageCorrection
open Catalog

def test (v : Person) (d a b c x p : Nat) := v=«abaye» ∧ p=d ∨ v=«rava» ∧ p=d+a+b+c+x

theorem criterion (d a b c x p : Nat) (h : test «abaye» d a b c x p) :
    test «rava» d a b c x p ↔ a+b=0 ∧ c+x=0 := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (d a b c x p : Nat) (h : test «rava» d a b c x p) :
    test «abaye» d a b c x (p-(a+b+c+x)) ∧ p≥d := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.AnimalDamageCorrection
