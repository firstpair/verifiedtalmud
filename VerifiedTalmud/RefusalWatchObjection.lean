import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 100b:15-16. An objection to Shmuel depends on whether an uncertain priestly lineage arose outside marriage.
MODEL: Model the proposed counterexample as service in a watch despite the disputed origin. In the two explanations considered, refusal supplies a possible alternative origin.
-/
namespace Talmud.RefusalWatchObjection
open Catalog

def test (v : Person) (f r s : Prop) := v=«shmuel-(amora)» ∧ ((f ∨ r) ∧ ¬(f ∧ s))

theorem criterion (f r s : Prop) (h : test «shmuel-(amora)» f r s) (p : s) :
    r ∧ ¬f ∧ ¬test «shmuel-(amora)» f False s := by
  simp [test] at * <;> grind

theorem boundary (f r : Prop) :
    test «shmuel-(amora)» f r False ∧ ¬test «shmuel-(amora)» f r True ↔ f := by
  simp [test] at * <;> grind

end Talmud.RefusalWatchObjection
