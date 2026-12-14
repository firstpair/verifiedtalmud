import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 10a:8-9. Rava challenges the priority of certainty using the immersion followed by discovery of an interposition.
MODEL: Assume actual immersion and discovery. Distinguish a presumption of continuing impurity from a rule that treats the act alone as conclusive. Handling the same material later need not amount to certainty it was absent before.
-/
namespace Talmud.InterpositionObjection
open Catalog

def test (v : Person) (c p : Prop) := v=«rava» ∧ ((p → c))

theorem criterion (c p : Prop) :
    ¬test «rava» c p ↔ ¬c ∧ p := by
  simp [test] at * <;> grind

theorem boundary (c p d : Prop) (h : ¬test «rava» c p) :
    test «rava» (c ∨ d) p ↔ d := by
  simp [test] at * <;> grind

end Talmud.InterpositionObjection
