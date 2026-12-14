import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 86b:5. Rav Pappa localizes the dispute by contrasting Rabbi Yohanan’s integrated transaction reading with independent stages.
MODEL: Track whether testimony concerns the complete transaction. The sale stage qualifies on both approaches, while earlier testimony is disputed.
-/
namespace Talmud.SaleEvidenceDependency
open Catalog

def test (v w : Person) (i s : Prop) := v=«rav-pappa» ∧ w=«rabbi-yochanan-b-napacha» ∧ (s ∨ i)

theorem criterion (i s : Prop) :
    test «rav-pappa» «rabbi-yochanan-b-napacha» i s ∧ ¬test «rav-pappa» «rabbi-yochanan-b-napacha» False s ↔ i ∧ ¬s := by
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (i : Prop) :
    (test «rav-pappa» «rabbi-yochanan-b-napacha» i False ↔ test «rav-pappa» «rabbi-yochanan-b-napacha» i True) ↔ i := by
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SaleEvidenceDependency
