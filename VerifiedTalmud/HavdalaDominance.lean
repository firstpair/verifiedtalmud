import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 33a:31-33. Rabbi Yoḥanan requires the cup after prayer. Rav Naḥman bar Yitzḥak argues a fortiori for prayer after the cup since prayer is primary.
MODEL: Model a discharge relation for the second obligation by the first act. The a fortiori bridge permits discharge by cup only if prayer can discharge cup. Leave the questioner unidentified.
-/
namespace Talmud.HavdalaDominance
open Catalog

def test (v : Person) (prayerSuffices cupSuffices : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬prayerSuffices ∨ v=«rav-nahman-b-yitzhak» ∧ (cupSuffices → prayerSuffices)

theorem criterion (p c : Prop) :
    test «rabbi-yochanan-b-napacha» p c ∧ test «rav-nahman-b-yitzhak» p c ↔ ¬p ∧ ¬c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (p c : Prop) :
    test «rabbi-yochanan-b-napacha» p c ∧ ¬test «rav-nahman-b-yitzhak» p c ↔ ¬p ∧ c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.HavdalaDominance
