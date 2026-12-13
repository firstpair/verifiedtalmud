import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 37b:7-9. Abaye objects from crumbs collected to an olive-bulk and the reply invokes the original large loaf.
MODEL: Model two separate parts x and y, an olive measure q and consumption within the stated interval t. Under the final response restrict the example to a large source loaf l. Do not generalize to every bread blessing.
-/
namespace Talmud.CrumbAggregationObjection
open Catalog

def test (v : Person) (t l : Prop) (q x y : Nat) := v=«abaye» ∧ (t ∧ l ∧ 0<q ∧ q≤x+y)

theorem criterion (q x y : Nat) (h : 0<q) :
    test «abaye» True True q x y ∧ ¬test «abaye» True True q x 0 ∧ ¬test «abaye» True True q 0 y ↔ x<q ∧ y<q ∧ q-x≤y := by
  simp [test] at * <;> omega

theorem boundary (t l : Prop) (q x y : Nat) (h : test «abaye» t l q x y) :
    (2*x≥q ∨ 2*y≥q) ∧ ¬test «abaye» t False q x y := by
  simp [test] at * <;> grind

end Talmud.CrumbAggregationObjection
