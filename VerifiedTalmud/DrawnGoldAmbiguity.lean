import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 30b:13-15. Samuel cites the second lexical witness while the school’s discussion raises an alternative reading for gold.
MODEL: Model the semantic argument alone. A gold reading could denote thread or the proposed sense. The additional citation supports only the proposed sense for purposes of the argument.
-/
namespace Talmud.DrawnGoldAmbiguity
open Catalog

def test (v : Person) (g t s : Prop) := v=«shmuel-(amora)» ∧ ((g ∨ t) ∧ (s → g))

theorem criterion (t s : Prop) :
    test «shmuel-(amora)» False t s ↔ t ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (g t : Prop) :
    test «shmuel-(amora)» g t False ∧ ¬test «shmuel-(amora)» g t True ↔ ¬g ∧ t := by
  simp [test] at * <;> grind

end Talmud.DrawnGoldAmbiguity
