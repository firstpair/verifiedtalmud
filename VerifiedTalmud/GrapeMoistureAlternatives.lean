import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 145a:2-3. Rabbi Yirmeya proposes a food-liquid dispute and Rav Pappa offers a disagreement about waste.
MODEL: For the challenged bread case let f and d mark willingness to count liquid going to food and liquid destined for loss. The first account uses f alone and the second fixes f true and tests d.
-/
namespace Talmud.GrapeMoistureAlternatives
open Catalog

def test (v : Person) (f d : Prop) := v=«rabbi-yirmeyah» ∧ f ∨ v=«rav-pappa» ∧ f ∧ d

theorem criterion (f d : Prop) :
    test «rabbi-yirmeyah» f d ∧ ¬test «rav-pappa» f d ↔ f ∧ ¬d := by
  simp [test,«rabbi-yirmeyah»,«rav-pappa»] at * <;> grind

theorem boundary (d : Prop) :
    (test «rav-pappa» True d ↔ test «rabbi-yirmeyah» d True) ∧ (test «rav-pappa» True d ↔ ¬test «rav-pappa» True (¬d)) := by
  simp [test,«rabbi-yirmeyah»,«rav-pappa»] at * <;> grind

end Talmud.GrapeMoistureAlternatives
