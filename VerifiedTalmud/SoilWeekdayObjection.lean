import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 113b:3. Rabbi Yishmael son of Rabbi Yose replies to Rabbi’s Sabbath question by a weekday prohibition.
MODEL: Test whether a proposed permission survives two independent bars, the all-day concern a and a special Sabbath objection s. Treat this as an analysis of the answer, not health advice.
-/
namespace Talmud.SoilWeekdayObjection
open Catalog

def test (v w : Person) (d a s : Prop) := v=«rabi» ∧ w=«rabbi-yishmael-b-yose» ∧ (¬a ∧ ¬(d ∧ s))

theorem criterion (a s : Prop) :
    test «rabi» «rabbi-yishmael-b-yose» False a s ∧ ¬test «rabi» «rabbi-yishmael-b-yose» True a s ↔ ¬a ∧ s := by
  simp [test,«rabi»,«rabbi-yishmael-b-yose»] at * <;> grind

theorem boundary (a d : Prop) :
    (test «rabi» «rabbi-yishmael-b-yose» d a True ↔ test «rabi» «rabbi-yishmael-b-yose» d a False) ↔ a ∨ ¬d := by
  simp [test,«rabi»,«rabbi-yishmael-b-yose»] at * <;> grind

end Talmud.SoilWeekdayObjection
