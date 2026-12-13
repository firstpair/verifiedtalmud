import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 69b:6. Rav Hisda appears in both chains locating a dispute about analogies to earlier generations.
MODEL: Isolate the legal classification by ordered age cutoffs. The lower bound is the disputed category, the upper the agreed threshold. The flag selects acceptance of the historical analogy. No interpolation of developmental facts.
-/
namespace Talmud.EarlierGenerationAnalogy
open Catalog

def test (v : Person) (a : Prop) (l u x : Nat) := v=«rav-chisda» ∧ (l<u ∧ (u≤x ∨ a ∧ l≤x))

theorem criterion (l u x : Nat) :
    test «rav-chisda» True l u x ∧ ¬test «rav-chisda» False l u x ↔ l≤x ∧ x<u := by
  simp [test] at * <;> grind

theorem boundary (l u x y : Nat) (q : test «rav-chisda» True l u x) (_h : ¬test «rav-chisda» False l u x) :
    test «rav-chisda» False l u (x+y) ↔ u-x≤y := by
  simp [test] at * <;> grind

end Talmud.EarlierGenerationAnalogy
