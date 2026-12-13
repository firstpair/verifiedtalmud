import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:1:13. Zeira distinguishes the incidents by both danger and the removal of idolatry.
MODEL: Use the two reported feature pairs as constraints, without interpreting either event as a judgment.
-/
namespace Talmud.FuneralParallelObjection
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rav-zera» ∧ (a ∧ ¬b ∧ ¬c ∧ d)

theorem criterion (a b c d : Prop) (h : test «rav-zera» a b c d) :
    ¬(a ↔ c) ∧ ¬(b ↔ d) ∧ ((a ∨ b) ↔ (c ∨ d)) := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rav-zera» a b c d) (x y : Prop) :
    ((a ∧ x ∨ b ∧ y) ↔ (c ∧ x ∨ d ∧ y)) ↔ (x ↔ y) := by
  simp [test] at * <;> grind

end Talmud.FuneralParallelObjection
