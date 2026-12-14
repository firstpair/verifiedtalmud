import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 32a:20-22. Shmuel reads Moses’ intercession as a willingness to bear loss if forgiveness is refused.
MODEL: Formalize the condition in the reported request, keeping requested erasure distinct from actual erasure. No claim about the outcome is made.
-/
namespace Talmud.IntercessionConditional
open Catalog

def test (v w : Person) (f e : Prop) := v=«shmuel-(amora)» ∧ w=«moses» ∧ (¬f → e)

theorem criterion (f e : Prop) :
    test «shmuel-(amora)» «moses» f e ∧ test «shmuel-(amora)» «moses» f (¬e) ↔ f := by
  simp [test,«shmuel-(amora)»,«moses»] at * <;> grind

theorem boundary (f e : Prop) (h : test «shmuel-(amora)» «moses» f e) :
    test «shmuel-(amora)» «moses» (¬f) e ↔ e := by
  simp [test,«shmuel-(amora)»,«moses»] at * <;> grind

end Talmud.IntercessionConditional
