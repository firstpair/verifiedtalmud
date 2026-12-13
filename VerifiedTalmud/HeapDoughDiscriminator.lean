import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:3:7. Rabbi Yohanan raises the choice between a mixed heap and mixed dough, which have contrary outcomes.
MODEL: Test a proposed common classifier using only the status of early separation. Compare the English interrogative reading of the heap clause with treating it as a denial. The classifier is hypothetical, not Rabbi Yohanan’s ruling.
-/
namespace Talmud.HeapDoughDiscriminator
open Catalog

def test (v : Person) (h d x y : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((h → x) ∧ (¬h → y) ∧ (d → ¬x) ∧ (¬d → ¬y))

theorem criterion (h d x y : Prop) (q : test «rabbi-yochanan-b-napacha» h d x y) :
    ¬(h ↔ d) ∧ ¬(x ↔ y) := by
  simp [test] at * <;> grind

theorem boundary (h x y : Prop) :
    test «rabbi-yochanan-b-napacha» h False x y ↔ h ∧ x ∧ ¬y := by
  simp [test] at * <;> grind

end Talmud.HeapDoughDiscriminator
