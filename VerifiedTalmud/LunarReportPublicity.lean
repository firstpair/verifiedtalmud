import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 22b:6. Ulla’s announcement prompts a rule extending credibility beyond distinguished informants.
MODEL: Represent personal standing and the publicly verifiable character of the report as alternative grounds for accepting a single messenger. This concerns an announcement after sanctification.
-/
namespace Talmud.LunarReportPublicity
open Catalog

def test (v : Person) (s g : Prop) := v=«ulla» ∧ (s ∨ g)

theorem criterion (s g : Prop) :
    test «ulla» s g ∧ ¬test «ulla» s False ↔ ¬s ∧ g := by
  simp [test] at * <;> grind

theorem boundary (s g : Prop) :
    (test «ulla» s g ↔ test «ulla» (¬s) g) ↔ g := by
  simp [test] at * <;> grind

end Talmud.LunarReportPublicity
