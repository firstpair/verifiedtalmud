import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 14b:16-17. Rava argues that repeated fifth provisions block extension even for the reading permitting two texts to teach.
MODEL: Count the field and house plus additional explicit instances. Assume three or more block extension in this argument only.
-/
namespace Talmud.MultipleFifthTexts
open Catalog

def test (v : Person) (p : Prop) (n : Nat) := v=«rava» ∧ ((p ∧ 2+n≤2))

theorem criterion (n : Nat) :
    test «rava» True n ∧ ¬test «rava» False n ↔ n=0 := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) (n : Nat) (h : 1≤n) :
    ¬test «rava» p n ∧ ¬test «rava» (¬p) (n+2) := by
  simp [test] at * <;> grind

end Talmud.MultipleFifthTexts
