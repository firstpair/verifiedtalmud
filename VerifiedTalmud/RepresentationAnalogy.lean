import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 2:1:4. The challenge to Rabbi Yohanan’s four classes targets the analogy for designation after childbirth.
MODEL: Let the minor precedent cover the first three classes and require either a viable minor analogy or the proposed independent wife precedent for the fourth. This tests argumentative coverage, not the underlying rule.
-/
namespace Talmud.RepresentationAnalogy
open Catalog

def test (v : Person) (m c y : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (m ∧ (c ∨ y))

theorem criterion (m c : Prop) :
    test «rabbi-yochanan-b-napacha» m c True ∧ ¬test «rabbi-yochanan-b-napacha» m c False ↔ m ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (m c y : Prop) (h : ¬c) :
    test «rabbi-yochanan-b-napacha» m c y ↔ (m ∧ y) := by
  simp [test] at * <;> grind

end Talmud.RepresentationAnalogy
