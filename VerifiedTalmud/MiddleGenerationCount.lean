import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 82a:12. Sumakhos reports Rabbi Meir’s double count for the intermediate generation.
MODEL: Count units of liability only. Combine independent one-link and two-link cases additively and compare with counting acts.
-/
namespace Talmud.MiddleGenerationCount
open Catalog

def test (v : Person) (one two units : Nat) := v=«rabbi-meir» ∧ units=one+2*two

theorem criterion (o t u : Nat) (h : test «rabbi-meir» o t u) :
    u-(o+t)=t ∧ (u=o+t ↔ t=0) := by
  simp [test] at * <;> grind

theorem boundary (o t u x y : Nat) (h : test «rabbi-meir» o t u) (k : test «rabbi-meir» x y u) (e : o+t=x+y) :
    o=x ∧ t=y := by
  simp [test] at * <;> grind

end Talmud.MiddleGenerationCount
