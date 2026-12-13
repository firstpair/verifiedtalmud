import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 52a:20. Shmuel’s reported classification includes crushing of a majority of the skull.
MODEL: Model the cited majority branch alone in equal units. Write x for affected and y for unaffected units, requiring strictly more than half. This is a formal reading of the threshold only.
-/
namespace Talmud.SkullMajorityCriterion
open Catalog

def test (v : Person) (x y : Nat) := v=«shmuel-(amora)» ∧ (x+y<2*x)

theorem criterion (x y : Nat) :
    (test «shmuel-(amora)» x y ↔ y<x) ∧ (¬test «shmuel-(amora)» x y ∧ ¬test «shmuel-(amora)» y x ↔ x=y) := by
  simp [test] at * <;> omega

theorem boundary (x y k : Nat) (_h : test «shmuel-(amora)» x y) :
    ¬test «shmuel-(amora)» x (y+k) ↔ x-y≤k := by
  simp [test] at * <;> omega

end Talmud.SkullMajorityCriterion
