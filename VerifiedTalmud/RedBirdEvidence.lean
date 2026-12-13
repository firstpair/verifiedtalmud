import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 63a:2. Rav Yehuda permits long-legged red birds here but excludes short red and long green birds of this type.
MODEL: Compare rules that would relax one requirement while keeping the other. Check only the three named cases, making no prediction about short green birds.
-/
namespace Talmud.RedBirdEvidence
open Catalog

def test (v : Person) (l r x y : Prop) := v=«rav-yehudah-b-yechezkel» ∧ ((l ∨ x) ∧ (r ∨ y))

theorem criterion (x y : Prop) :
    test «rav-yehudah-b-yechezkel» True True x y ∧ ¬test «rav-yehudah-b-yechezkel» False True x y ∧ ¬test «rav-yehudah-b-yechezkel» True False x y ↔ ¬x ∧ ¬y := by
  simp [test] at * <;> grind

theorem boundary (x y : Prop) :
    (test «rav-yehudah-b-yechezkel» False True x y ↔ test «rav-yehudah-b-yechezkel» True False x y) ↔ (x ↔ y) := by
  simp [test] at * <;> grind

end Talmud.RedBirdEvidence
