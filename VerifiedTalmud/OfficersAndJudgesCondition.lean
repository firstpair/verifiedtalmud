import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98a:8. Rabbi Simlai transmits Rabbi Elazar son of Rabbi Shimon’s condition about judges and officers before the coming of the son of David.
MODEL: Use counts of offices remaining in the stated order. This is a necessary historical condition in the homily, not a sufficient prediction or instruction.
-/
namespace Talmud.OfficersAndJudgesCondition
open Catalog

def test (v w : Person) (c : Prop) (j o : Nat) := v=«rabbi-simlai» ∧ w=«rabbi-elazar-b-shimon» ∧ ((c → j=0 ∧ o=0))

theorem criterion (j o : Nat) :
    (test «rabbi-simlai» «rabbi-elazar-b-shimon» True j o ∧ test «rabbi-simlai» «rabbi-elazar-b-shimon» False j o) ↔ j+o=0 := by
  simp [test,«rabbi-simlai»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (j o a b : Nat) :
    test «rabbi-simlai» «rabbi-elazar-b-shimon» True (j+a) (o+b) ↔ test «rabbi-simlai» «rabbi-elazar-b-shimon» True j o ∧ test «rabbi-simlai» «rabbi-elazar-b-shimon» True a b := by
  simp [test,«rabbi-simlai»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.OfficersAndJudgesCondition
