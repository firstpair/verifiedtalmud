import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 57b:10. The exposition gives a necessary condition for effective prayer through Jacob’s descendants and a parallel condition through Esau’s descendants.
MODEL: Keep the two predicates separate and test only the direction explicitly given.
-/
namespace Talmud.AncestryNecessity
open Catalog

def test (v : Person) (o k : Prop) := (v=«jacob» ∨ v=«esau») ∧ (o → k)

theorem criterion (o p j k : Prop) (h : test «jacob» o j) (r : test «esau» p k) (q : ¬(j ∧ k)) :
    ¬(o ∧ p) := by
  simp [test,«jacob»,«esau»] at * <;> grind

theorem boundary (j k : Prop) :
    (test «jacob» False j ∧ test «esau» False k) ∧ ((test «jacob» True j ∧ test «esau» True k) ↔ j ∧ k) := by
  simp [test,«jacob»,«esau»] at * <;> grind

end Talmud.AncestryNecessity
