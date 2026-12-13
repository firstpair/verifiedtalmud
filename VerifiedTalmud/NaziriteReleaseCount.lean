import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 8:2:13. Rabbi Shimon’s cited statement releases two restrictions once one of the blood applications is made.
MODEL: Count completed applications in two batches. Other independent prohibitions are not tested.
-/
namespace Talmud.NaziriteReleaseCount
open Catalog

def test (v : Person) (x y : Nat) := v=«shimon-bar-yochai» ∧ (1≤x+y)

theorem criterion (x y : Nat) :
    test «shimon-bar-yochai» x y ↔ test «shimon-bar-yochai» x 0 ∨ test «shimon-bar-yochai» 0 y := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    test «shimon-bar-yochai» (x+1) y ∧ ¬test «shimon-bar-yochai» x y ↔ x=0 ∧ y=0 := by
  simp [test] at * <;> grind

end Talmud.NaziriteReleaseCount
