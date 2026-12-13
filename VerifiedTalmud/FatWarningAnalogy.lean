import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 3:1:2. Rabbi Abbahu transmits Rabbi Yohanan’s example of intentional consumption of forbidden fat with error about the sacrifice.
MODEL: Within the specified case a warning gives lashes in addition to an offering. Assume lashes require warning. This is a proposed analogy, not the conclusion about oaths.
-/
namespace Talmud.FatWarningAnalogy
open Catalog

def test (v r : Person) (w l o : Prop) := v=«rabbi-abahu» ∧ r=«rabbi-yochanan-b-napacha» ∧ ((w → l ∧ o) ∧ (l → w))

theorem criterion (w l o : Prop) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» w l o) :
    (l → o) ∧ (¬o → ¬w) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (l o : Prop) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» l l o ↔ (l → o) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FatWarningAnalogy
