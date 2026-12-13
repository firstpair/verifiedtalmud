import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 2b:6-9. Rava’s fifteenth-day inference is defended against exempting walled towns or giving them both days.
MODEL: Restrict to the three proposed walled-town schedules. Universal participation excludes a schedule with no celebration, while textual separation excludes celebrating on both days.
-/
namespace Talmud.WalledTownAlternatives
open Catalog

def test (v : Person) (a b : Prop) := v=«rava» ∧ ((a → b) ∧ (a ∨ b) ∧ ¬(a ∧ b))

theorem criterion (a b : Prop) :
    test «rava» a b ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (h : a → b) (q : ¬test «rava» a b) :
    a ↔ b := by
  simp [test] at * <;> grind

end Talmud.WalledTownAlternatives
