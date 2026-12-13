import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 6:1:11. Rabbi Yaakov bar Aha limits the general rule linking the opening bread blessing to the three concluding blessings.
MODEL: Model the proposed biconditional only where the rule applies. A smaller portion is a counterexample if the opening remains obligatory without the closing.
-/
namespace Talmud.BreadOpeningCounterexample
open Catalog

def test (v : Person) (s o f : Prop) := v=«rabbi-yaakov-b-acha» ∧ ((s → (o ↔ f)))

theorem criterion (s o f : Prop) (h : test «rabbi-yaakov-b-acha» s o f) (q : o) (k : ¬f) :
    ¬s ∧ ¬test «rabbi-yaakov-b-acha» True o f := by
  simp [test] at * <;> grind

theorem boundary (s o f : Prop) (h : test «rabbi-yaakov-b-acha» s o f) (q : s) :
    (¬o ↔ ¬f) ∧ ¬test «rabbi-yaakov-b-acha» s (¬o) f := by
  simp [test] at * <;> grind

end Talmud.BreadOpeningCounterexample
