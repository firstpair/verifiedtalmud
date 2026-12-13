import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:5:3. Levi invokes the commandments and Simon the references to lying down and rising.
MODEL: Test availability of the stated reasons in hypothetical selections. Do not infer sufficiency to replace the prescribed text.
-/
namespace Talmud.DailyReadingReasons
open Catalog

def test (v : Person) (commands lying rising : Prop) := v=«rabbi-levi» ∧ commands ∨ v=«rabbi-simon» ∧ lying ∧ rising

theorem criterion (c l r : Prop) :
    test «rabbi-levi» c l r ∧ ¬test «rabbi-simon» c l r ↔ c ∧ (¬l ∨ ¬r) := by
  simp [test,«rabbi-levi»,«rabbi-simon»] at * <;> grind

theorem boundary (c l r : Prop) :
    test «rabbi-simon» c l r ∧ ¬test «rabbi-levi» c l r ↔ l ∧ r ∧ ¬c := by
  simp [test,«rabbi-levi»,«rabbi-simon»] at * <;> grind

end Talmud.DailyReadingReasons
