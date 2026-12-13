import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 24a:10-11. Abaye asks whether Rav Yosef’s reported ruling entails a disagreement.
MODEL: Model selection of a view with the alternative left open. Distinguish the decision from an added premise that only opposed views are selected.
-/
namespace Talmud.EnclosureAttribution
open Catalog

def test (v w : Person) (s o d : Prop) := v=«abaye» ∧ w=«rav-yosef-b-chiyya» ∧ (s ∧ (d ↔ ¬o))

theorem criterion (s o : Prop) :
    (test «abaye» «rav-yosef-b-chiyya» s o True ∨ test «abaye» «rav-yosef-b-chiyya» s o False) ↔ s := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (s o d : Prop) (h : test «abaye» «rav-yosef-b-chiyya» s o d) :
    (s → d) ↔ ¬o := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.EnclosureAttribution
