import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 79b:12-13. Rav Yosef objects to the first version of Rav’s restriction on the orchard dispute.
MODEL: Compare which field is disputed before and after the objection. Use the second person for the objection’s counterexample, not as author of the revision.
-/
namespace Talmud.OrchardRevision
open Catalog

def test (v : Person) (o r : Prop) := v=«rav» ∧ (o ↔ ¬r) ∨ v=«rav-yosef-b-chiyya» ∧ ¬o

theorem criterion (o r : Prop) :
    test «rav» o r ∧ test «rav-yosef-b-chiyya» o r ↔ ¬o ∧ r := by
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (o r : Prop) :
    test «rav» o r ↔ ¬test «rav» o (¬r) := by
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.OrchardRevision
