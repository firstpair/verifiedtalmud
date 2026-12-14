import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 83b:1. The principle excludes forbidding an item belonging to another.
MODEL: Apply the ownership condition separately to two agents with exclusive title between them. Only legal possibility, not actual effect, is tested.
-/
namespace Talmud.OwnershipExclusionTransfer
open Catalog

def test (a b o : Prop) := (a → o) ∧ (b → ¬o)

theorem criterion (a b o : Prop) (h : test a b o) :
    ¬(a ∧ b) ∧ (a → ¬test a b (¬o)) := by
  simp [test] at * <;> grind

theorem boundary (a b o : Prop) :
    test a b o ∧ test a b (¬o) ↔ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.OwnershipExclusionTransfer
