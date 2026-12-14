import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 105b:8-9. Rabbi Zeira answers the question about counting degrees by human contact transmission.
MODEL: Compare two candidate classifications under the answer without supplying the disputed object’s contact status.
-/
namespace Talmud.ContactCountingBridge
open Catalog

def test (v : Person) (c d : Prop) := v=«rav-zera» ∧ ((c ↔ d))

theorem criterion (c x d y : Prop) (h : test «rav-zera» c d) (k : test «rav-zera» x y) :
    (c ↔ x) ↔ (d ↔ y) := by
  simp [test] at * <;> grind

theorem boundary (c d : Prop) (q : test «rav-zera» c d) :
    ¬test «rav-zera» (¬c) d ∧ test «rav-zera» (¬c) (¬d) := by
  simp [test] at * <;> grind

end Talmud.ContactCountingBridge
