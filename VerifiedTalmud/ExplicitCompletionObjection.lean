import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 55a:22-24. Rav Ashi argues from the need for a special completion clause.
MODEL: Assume a completion clause is nonredundant only if ordinary prohibitions have a lower threshold or the text has another function. The latter is a test of the argument’s dependence on interpretation.
-/
namespace Talmud.ExplicitCompletionObjection
open Catalog

def test (v : Person) (c o a : Prop) := v=«rav-ashi» ∧ ((c → ¬o ∨ a))

theorem criterion (c o a : Prop) (h : test «rav-ashi» c o a) (q : c) :
    (o → a) ∧ (¬a → ¬test «rav-ashi» c True a) := by
  simp [test] at * <;> grind

theorem boundary (c o : Prop) :
    test «rav-ashi» c o True ∧ ¬test «rav-ashi» c o False ↔ c ∧ o := by
  simp [test] at * <;> grind

end Talmud.ExplicitCompletionObjection
