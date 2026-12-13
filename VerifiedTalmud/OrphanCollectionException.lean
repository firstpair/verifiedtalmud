import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 49b:12-13. Rava argues from Rabbi Meir’s intermediate collection but the response permits an orphan-estate exception.
MODEL: Test the inference assuming ordinary orphan collection gives only the lowest grade. Allow a special marriage-contract exception only as a possibility.
-/
namespace Talmud.OrphanCollectionException
open Catalog

def test (v w : Person) (o e x : Prop) := v=«rava» ∧ w=«rabbi-meir» ∧ (x ∧ (o → e ∨ ¬x))

theorem criterion (o e : Prop) :
    test «rava» «rabbi-meir» o e True ∧ ¬test «rava» «rabbi-meir» o False True ↔ o ∧ e := by
  simp [test,«rava»,«rabbi-meir»] at * <;> grind

theorem boundary (e x : Prop) :
    test «rava» «rabbi-meir» True e x ∧ test «rava» «rabbi-meir» False e x ↔ e ∧ x := by
  simp [test,«rava»,«rabbi-meir»] at * <;> grind

end Talmud.OrphanCollectionException
