import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:8:5. Rabbi Simon reports assigning an uncertain fall to the box already known affected but rejects the reverse inference.
MODEL: For the two fifty-seah boxes assume exactly one fall known and the indicated inadvertent additions sufficient for their respective boxes.
-/
namespace Talmud.PriorBasketDamage
open Catalog

def test (v : Person) (k x y : Prop) := v=«rabbi-simon» ∧ (x ∧ (k ∨ y))

theorem criterion (x y : Prop) :
    test «rabbi-simon» True x y ∧ ¬test «rabbi-simon» False x y ↔ x ∧ ¬y := by
  simp [test] at * <;> grind

theorem boundary (k y : Prop) :
    (test «rabbi-simon» k True y ↔ ¬test «rabbi-simon» k False y) ↔ k ∨ y := by
  simp [test] at * <;> grind

end Talmud.PriorBasketDamage
