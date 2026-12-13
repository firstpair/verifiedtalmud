import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 61a:11-12. The joint instruction and separate fulfillment are reconciled without duplicate waving.
MODEL: Count one joint act or separate acts, requiring each item covered exactly once.
-/
namespace Talmud.JointSeparateWaving
open Catalog

def test (j a b : Nat) := j+a=1 ∧ j+b=1

theorem criterion (j a b : Nat) (q : test j a b) :
    a=b ∧ j≤1 ∧ j+a+b=2-j := by
  simp [test] at * <;> grind

theorem boundary (j a b : Nat) (q : test j a b) :
    ¬test (j+1) a b ∧ ¬test j (a+1) b := by
  simp [test] at * <;> grind

end Talmud.JointSeparateWaving
