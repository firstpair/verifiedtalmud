import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 44a:10-13. Rav Pappa challenges Shmuel and the reply distinguishes loss of the jaw from complete displacement of the attached structures.
MODEL: Compare permissibility on the single issue discussed. Assume the jaw is absent throughout. Let d denote complete dislocation and p an unrelated defect. The objection to Shmuel remains unresolved here.
-/
namespace Talmud.JawRemovalProofLimit
open Catalog

def test (v : Person) (d p : Prop) := ¬p ∧ (v=«shmuel-(amora)» ∨ v=«rav-pappa» ∧ ¬d)

theorem criterion (d p : Prop) :
    test «shmuel-(amora)» d p ∧ ¬test «rav-pappa» d p ↔ d ∧ ¬p := by
  simp [test,«rav-pappa»,«shmuel-(amora)»] at * <;> grind

theorem boundary (d p : Prop) :
    test «rav-pappa» d p ∧ ¬test «rav-pappa» (¬d) p ↔ ¬d ∧ ¬p := by
  simp [test,«rav-pappa»,«shmuel-(amora)»] at * <;> grind

end Talmud.JawRemovalProofLimit
