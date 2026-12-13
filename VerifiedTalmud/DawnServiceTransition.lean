import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:1:10. Rabbi distinguishes the overnight transition and Rabbi Elazar son of Rabbi Shimon distinguishes continuing service from a fresh start.
MODEL: Compare a night-to-day transition only. Assume renewed sanctification is required at a new start and the second report preserves continuous subsidiary service.
-/
namespace Talmud.DawnServiceTransition
open Catalog

def test (v : Person) (c s : Prop) := v=«rabi» ∧ s ∨ v=«rabbi-elazar-b-shimon» ∧ (s ↔ ¬c)

theorem criterion (c s : Prop) :
    test «rabi» c s ∧ test «rabbi-elazar-b-shimon» c s ↔ ¬c ∧ s := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (c s : Prop) (q : test «rabbi-elazar-b-shimon» c s) :
    test «rabi» c (¬s) ↔ c := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.DawnServiceTransition
