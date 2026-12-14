import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 12a:7-8. After Moses receives reassurance, Aaron still needs a parallel drawn between the brothers.
MODEL: Compare the initial exclusion of misuse by Moses with the further inference to Aaron. Restrict the latter to the narrated oil.
-/
namespace Talmud.BrothersMisuseInference
open Catalog

def test (v w : Person) (p m a : Prop) := v=«moses» ∧ w=«aaron» ∧ (¬m ∧ (p → (m ↔ a)))

theorem criterion (m a : Prop) :
    test «moses» «aaron» False m a ∧ ¬test «moses» «aaron» True m a ↔ ¬m ∧ a := by
  simp [test,«moses»,«aaron»] at * <;> grind

theorem boundary (p m : Prop) :
    test «moses» «aaron» p m True ∧ test «moses» «aaron» p m False ↔ ¬p ∧ ¬m := by
  simp [test,«moses»,«aaron»] at * <;> grind

end Talmud.BrothersMisuseInference
