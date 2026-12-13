import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 8b:2-3. Ḥiyya bar Rav of Difti teaches Rav Beivai bar Abaye how eating and drinking on the ninth count as fasting both days.
MODEL: Apply the analogy to Beivai’s planned day. Record the two credited dates separately from actual observance on the tenth.
-/
namespace Talmud.BeivaiNinthDayCredit
open Catalog

def test (v : Person) (eats drinks keepsTenth : Prop) (day : Nat) := v=«rav-bivi-b-abaye» ∧ (eats ∧ drinks ∧ (day=9 ∨ day=10) ∨ keepsTenth ∧ day=10)

theorem criterion (e d t : Prop) :
    test «rav-bivi-b-abaye» e d t 9 ∧ test «rav-bivi-b-abaye» e d t 10 ↔ e ∧ d := by
  simp [test] at * <;> grind

theorem boundary (e d t : Prop) :
    test «rav-bivi-b-abaye» e d t 10 ∧ ¬test «rav-bivi-b-abaye» e d t 9 ↔ t ∧ ¬(e ∧ d) := by
  simp [test] at * <;> grind

end Talmud.BeivaiNinthDayCredit
