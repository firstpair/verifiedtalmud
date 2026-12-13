import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 91b:10. The interpretation of Jashubi Lehem invokes Ruth’s return and attachment while retaining Moabite origin.
MODEL: Compare a reading requiring return and attachment with one additionally treating local origin as necessary. Treat Moabite and local origins as exclusive for this comparison, not origin and affiliation.
-/
namespace Talmud.RuthReturnInference
open Catalog

def test (v : Person) (m r a x : Prop) := v=«ruth» ∧ (r ∧ a ∧ (x → ¬m))

theorem criterion (m r a : Prop) :
    test «ruth» m r a False ∧ ¬test «ruth» m r a True ↔ m ∧ r ∧ a := by
  simp [test] at * <;> grind

theorem boundary (r x : Prop) :
    test «ruth» True r True x ∧ test «ruth» False r True x ↔ r ∧ ¬x := by
  simp [test] at * <;> grind

end Talmud.RuthReturnInference
