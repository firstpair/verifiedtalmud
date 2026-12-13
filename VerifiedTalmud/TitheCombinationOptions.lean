import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 8b:6-7. Rav Hisda proposes pooled money for one bull and Rav Sheshet is read as adding the animal alternative.
MODEL: Model feasibility given a price, ordinary and tithe funds, and an independently feasible animal combination. The first option is a proposal and not a prohibition of alternatives.
-/
namespace Talmud.TitheCombinationOptions
open Catalog

def test (v : Person) (a : Prop) (x y p : Nat) := v=«rav-chisda» ∧ p≤x+y ∨ v=«rav-sheshet» ∧ (p≤x+y ∨ a)

theorem criterion (a : Prop) (x y p : Nat) :
    test «rav-sheshet» a x y p ∧ ¬test «rav-chisda» a x y p ↔ a ∧ x+y<p := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

theorem boundary (a : Prop) (x y p : Nat) (h : ¬a) :
    (test «rav-sheshet» a x y p ↔ p-x≤y) ∧ (test «rav-chisda» a x y p ↔ test «rav-sheshet» a x y p) := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

end Talmud.TitheCombinationOptions
