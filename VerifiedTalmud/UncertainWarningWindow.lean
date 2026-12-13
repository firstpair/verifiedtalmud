import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 8:1:6. Rabbi Yohanan and Resh Lakish differ over a doubtful warning applied to both periods.
MODEL: Test admissibility of the warning alone. Compare definite coverage of both possibilities with at least one possible application, excluding unrelated warnings.
-/
namespace Talmud.UncertainWarningWindow
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (a ∨ b) ∨ v=«rabbi-shimon-b-lakish» ∧ a ∧ b

theorem criterion (a b : Prop) :
    test «rabbi-yochanan-b-napacha» a b ∧ ¬test «rabbi-shimon-b-lakish» a b ↔ (a ↔ ¬b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-shimon-b-lakish» a b ↔ ¬test «rabbi-yochanan-b-napacha» (¬a) (¬b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.UncertainWarningWindow
