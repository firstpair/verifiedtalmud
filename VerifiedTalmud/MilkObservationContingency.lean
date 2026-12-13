import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 39b:14-15. The Gemara distinguishes seeing while seated from the ability to see by standing.
MODEL: In this reported argument test sufficient circumstances only. Let n denote possible nonkosher milk, s present visibility and a visibility on standing. Compare the objection with the accepted deterrence premise.
-/
namespace Talmud.MilkObservationContingency
open Catalog

def test (d n s a : Prop) := ¬n ∨ s ∨ d ∧ a

theorem criterion (n s a : Prop) :
    test True n s a ∧ ¬test False n s a ↔ n ∧ ¬s ∧ a := by
  simp [test] at * <;> grind

theorem boundary (n s : Prop) :
    (test True n s True ↔ test True n s False) ↔ ¬n ∨ s := by
  simp [test] at * <;> grind

end Talmud.MilkObservationContingency
