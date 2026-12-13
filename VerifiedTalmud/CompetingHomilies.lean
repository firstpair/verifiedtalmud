import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 32b:3. Rabbi Elazar son of Rabbi Shimon invokes vows, Rabbi invokes neglect of study. The same verse is offered for both.
MODEL: Test whether the proposed textual grounds discriminate two readings. These are homiletic associations only, without empirical inference.
-/
namespace Talmud.CompetingHomilies
open Catalog

def test (v : Person) (vows neglect verse : Prop) := verse ∧ (v=«rabbi-elazar-b-shimon» ∧ vows ∨ v=«rabi» ∧ neglect)

theorem criterion (v n s : Prop) :
    (test «rabbi-elazar-b-shimon» v n s ↔ test «rabi» v n s) ↔ (s → (v ↔ n)) := by
  simp [test,«rabbi-elazar-b-shimon»,«rabi»] at * <;> grind

theorem boundary (v n : Prop) :
    test «rabbi-elazar-b-shimon» v n True ∧ test «rabi» v n True ↔ v ∧ n := by
  simp [test,«rabbi-elazar-b-shimon»,«rabi»] at * <;> grind

end Talmud.CompetingHomilies
