import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:5:8. Rabbi Yonah distinguishes the initial blessing from the later point where monetary liability is owed.
MODEL: Test the stated objection only, modeling the later case as a change from the original object to a money debt.
-/
namespace Talmud.StolenMatzahStages
open Catalog

def test (v : Person) (s l m : Prop) := v=«rabbi-yonah» ∧ (s ∧ ¬(l ∧ m))

theorem criterion (s m : Prop) :
    test «rabbi-yonah» s False m ∧ ¬test «rabbi-yonah» s True m ↔ s ∧ m := by
  simp [test] at * <;> grind

theorem boundary (s l : Prop) :
    test «rabbi-yonah» s l False ∧ ¬test «rabbi-yonah» s l True ↔ s ∧ l := by
  simp [test] at * <;> grind

end Talmud.StolenMatzahStages
