import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 23b:18. Resh Lakish contrasts an explicit half measure with a general oath under Rabbi Akiva.
MODEL: Restrict to the cited subthreshold case. Compare two sufficiency routes distinguished by specification, taking the general case only under the any-amount view.
-/
namespace Talmud.PartialMeasureOath
open Catalog

def test (v w : Person) (s g k : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-akiva» ∧ ((s ∧ ¬g) ∨ (¬s ∧ g ∧ k))

theorem criterion (s g : Prop) :
    test «rabbi-shimon-b-lakish» «rabbi-akiva» s g True ∧ ¬test «rabbi-shimon-b-lakish» «rabbi-akiva» s g False ↔ ¬s ∧ g := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

theorem boundary (s g k : Prop) (q : s ↔ ¬g) :
    test «rabbi-shimon-b-lakish» «rabbi-akiva» s g k ↔ (g → k) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

end Talmud.PartialMeasureOath
