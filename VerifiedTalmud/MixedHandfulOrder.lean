import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 106a:18-22. Rava’s two removals meet Abaye’s concern that offering a putative gift first might diminish the obligatory remainder.
MODEL: Assume strict order and a live possibility that all flour is obligatory. Check only this particular obstacle, leaving the reverse order’s separate objection open.
-/
namespace Talmud.MixedHandfulOrder
open Catalog

def test (v w : Person) (g : Prop) (x y : Nat) := v=«abaye» ∧ w=«rava» ∧ (x≠y ∧ (g → ¬(y<x)))

theorem criterion (x y : Nat) :
    test «abaye» «rava» True x y ∧ test «abaye» «rava» False x y ↔ x<y := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (x y : Nat) :
    test «abaye» «rava» False x y ∧ ¬test «abaye» «rava» True x y ↔ y<x := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.MixedHandfulOrder
