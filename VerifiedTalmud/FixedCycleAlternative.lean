import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 12a:10. Rava reconstructs Shmuel’s rule from an unoffered distinction based on cycle regularity.
MODEL: Flags mark fixed cycle, handling pure items and selection of the unoffered alternative. Test the examination requirement on these grounds alone, without treating silence as generally decisive.
-/
namespace Talmud.FixedCycleAlternative
open Catalog

def test (v w : Person) (f t a : Prop) := v=«rava» ∧ w=«shmuel-(amora)» ∧ (t ∨ a ∧ ¬f)

theorem criterion (f t : Prop) :
    test «rava» «shmuel-(amora)» f t True ∧ ¬test «rava» «shmuel-(amora)» f t False ↔ ¬f ∧ ¬t := by
  simp [test,«rava»,«shmuel-(amora)»] at * <;> grind

theorem boundary (f t a : Prop) :
    (test «rava» «shmuel-(amora)» f t a ↔ test «rava» «shmuel-(amora)» (¬f) t a) ↔ t ∨ ¬a := by
  simp [test,«rava»,«shmuel-(amora)»] at * <;> grind

end Talmud.FixedCycleAlternative
