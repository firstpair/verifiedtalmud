import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 23b:13. Rava contrasts repeated denials of deposits with a prohibition already binding under a general oath.
MODEL: One later specification, assuming all other liability conditions. Deposit denials can accumulate, while an existing prohibition blocks a second charge.
-/
namespace Talmud.RepeatedOathContrast
open Catalog

def test (v : Person) (d g x : Prop) := v=«rava» ∧ ((x ↔ d ∨ ¬g))

theorem criterion (g x : Prop) :
    test «rava» True g x ∧ ¬test «rava» False g x ↔ g ∧ x := by
  simp [test] at * <;> grind

theorem boundary (d g : Prop) (q : test «rava» d g False) :
    test «rava» (¬d) g True ∧ test «rava» d (¬g) True ∧ g := by
  simp [test] at * <;> grind

end Talmud.RepeatedOathContrast
