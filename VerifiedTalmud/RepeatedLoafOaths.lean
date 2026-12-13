import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 3b:8. Rabbi Yirmeya presents Rabbi Abbahu with three repeated loaf oaths producing one violation.
MODEL: Count the first declaration as operative and let x and y be incremental violation counts for repetitions. Assume nonnegative contributions and the reported total. Preserve the distinction between count and form of liability.
-/
namespace Talmud.RepeatedLoafOaths
open Catalog

def test (v w : Person) (x y : Nat) := v=«rabbi-yirmeyah» ∧ w=«rabbi-abahu» ∧ (1+x+y=1)

theorem criterion (x y : Nat) (h : test «rabbi-yirmeyah» «rabbi-abahu» x y) :
    x=0 ∧ y=0 := by
  simp [test,«rabbi-yirmeyah»,«rabbi-abahu»] at * <;> grind

theorem boundary (x y a b : Nat) (h : test «rabbi-yirmeyah» «rabbi-abahu» x y) :
    test «rabbi-yirmeyah» «rabbi-abahu» (x+a) (y+b) ↔ a+b=0 := by
  simp [test,«rabbi-yirmeyah»,«rabbi-abahu»] at * <;> grind

end Talmud.RepeatedLoafOaths
