import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 29b:5-7. Rabbi Yishmael challenges Rabbi Yehoshua’s second explanation by asking why benefit is not forbidden.
MODEL: Treat the proposed cause as implying a benefit restriction. Test the objection, not an ultimate ruling.
-/
namespace Talmud.CheeseObjectionCases
open Catalog

def test (v : Person) (respondent : Person) (cause ban : Prop) := v=«rabbi-yishmael-b-elisha» ∧ respondent=«rabbi-yehoshua-b-hananyah» ∧ (cause → ban)

theorem exclude (c b : Prop) (h : test «rabbi-yishmael-b-elisha» «rabbi-yehoshua-b-hananyah» c b) (x : ¬b) :
    ¬c ∧ ¬test «rabbi-yishmael-b-elisha» «rabbi-yehoshua-b-hananyah» True b := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem underdetermined (b : Prop) :
    (test «rabbi-yishmael-b-elisha» «rabbi-yehoshua-b-hananyah» True b ∧ test «rabbi-yishmael-b-elisha» «rabbi-yehoshua-b-hananyah» False b) ↔ b := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.CheeseObjectionCases
