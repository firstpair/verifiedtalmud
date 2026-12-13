import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 4:6:2-3. The discussion contrasts Reish Lakish’s exclusion of a monetary award alongside lashes with Rabbi Meir’s allowance of both.
MODEL: Test the active monetary prerequisite only, leaving the contested treatment of lost gains open.
-/
namespace Talmud.MoneyPrerequisite
open Catalog

def test (v : Person) (claim penalty : Prop) := claim ∧ (v=«rabbi-meir» ∨ ¬penalty)

theorem divide (c p : Prop) :
    (test «rabbi-meir» c p ∧ ¬test «rabbi-shimon-b-lakish» c p) ↔ c ∧ p := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-meir»] at * <;> grind

theorem recover (c p : Prop) (h : test «rabbi-meir» c p) :
    (test «rabbi-shimon-b-lakish» c p ↔ ¬p) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-meir»] at * <;> grind

end Talmud.MoneyPrerequisite
