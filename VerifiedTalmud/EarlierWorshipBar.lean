import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:4:6. Rabbi and Rabbi Shimon ben Menasya agree on the permanent effect of prior Israelite worship.
MODEL: Model resistance to annulment from this cause alone. Two periods of worship history may independently establish it. Ownership alone does not enter.
-/
namespace Talmud.EarlierWorshipBar
open Catalog

def test (v w : Person) (a b : Prop) := v=«rabi» ∧ w=«rabbi-shimon-b-menasya» ∧ (a ∨ b)

theorem criterion (a b : Prop) (q : test «rabi» «rabbi-shimon-b-menasya» a b) :
    (¬test «rabi» «rabbi-shimon-b-menasya» a False ↔ b ∧ ¬a) ∧ (¬test «rabi» «rabbi-shimon-b-menasya» False b ↔ a ∧ ¬b) := by
  simp [test,«rabi»,«rabbi-shimon-b-menasya»] at * <;> grind

theorem boundary (a b c : Prop) :
    test «rabi» «rabbi-shimon-b-menasya» (a ∨ b) c ↔ test «rabi» «rabbi-shimon-b-menasya» a b ∨ test «rabi» «rabbi-shimon-b-menasya» b c := by
  simp [test,«rabi»,«rabbi-shimon-b-menasya»] at * <;> grind

end Talmud.EarlierWorshipBar
