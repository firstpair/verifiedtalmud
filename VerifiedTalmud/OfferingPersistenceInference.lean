import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 8a:13-14. The baraita rules out requiring an offering at two occurrences but losing it at three.
MODEL: Represent a split classification by unequal requirements and the prefix argument by persistence on the same sequence.
-/
namespace Talmud.OfferingPersistenceInference
open Catalog

def test (a b : Prop) := ¬(a ↔ b) ∧ (a → b)

theorem criterion (a b : Prop) :
    test a b ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (h : test a b) (q : b → c) :
    test a c ∧ ¬test b c := by
  simp [test] at * <;> grind

end Talmud.OfferingPersistenceInference
