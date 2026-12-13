import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 28b:4. The report of advice to Rabbi Abbahu alternates between Rabbi Yohanan and the study hall.
MODEL: Test attribution only. Let j and s mark the two reports and r receipt of advice. Assume one reported source per version, without inferring mutually exclusive historical involvement or assessing the medical content.
-/
namespace Talmud.AbbahuAttributionLimits
open Catalog

def test (v w : Person) (j s r : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬(j ↔ s) ∧ (j → r) ∧ (s → r))

theorem criterion (j s r : Prop) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» j s r) :
    r ∧ test «rabbi-abahu» «rabbi-yochanan-b-napacha» s j r := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (j r : Prop) :
    (test «rabbi-abahu» «rabbi-yochanan-b-napacha» j True r ∨ test «rabbi-abahu» «rabbi-yochanan-b-napacha» j False r) ↔ r := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AbbahuAttributionLimits
