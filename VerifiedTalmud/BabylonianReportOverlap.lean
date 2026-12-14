import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 77b:13. Rabbi Hanina and Rabbi Yohanan offer distinct accounts of Babylonian customs.
MODEL: Compare the two sets of reported conditions only. Let b denote the shared food, h the specific drink, d the general drink and e the additional bathing custom. No claim of clinical efficacy.
-/
namespace Talmud.BabylonianReportOverlap
open Catalog

def test (v : Person) (b h d e : Prop) := b ∧ ((v=«rabbi-chanina-b-chama» ∧ h) ∨ (v=«rabbi-yochanan-b-napacha» ∧ d ∧ e))

theorem criterion (b h d e : Prop) (q : h → d) :
    test «rabbi-chanina-b-chama» b h d e ∧ ¬test «rabbi-yochanan-b-napacha» b h d e ↔ b ∧ h ∧ ¬e := by
  simp [test,«rabbi-chanina-b-chama»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (b h d e : Prop) :
    test «rabbi-yochanan-b-napacha» b h d e ∧ ¬test «rabbi-chanina-b-chama» b h d e ↔ b ∧ d ∧ e ∧ ¬h := by
  simp [test,«rabbi-chanina-b-chama»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.BabylonianReportOverlap
