import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 1:3:1. The Mishnah distinguishes three through nine trees from the unconditional density exception at ten.
MODEL: Use a single flag for satisfying the fig-yield test without deciding how to calculate uneven productivity. Only whole-plot permission is tested.
-/
namespace Talmud.WholePlotTreeThreshold
open Catalog

def test (f : Prop) (n : Nat) := (3≤n ∧ f) ∨ 10≤n

theorem criterion (n : Nat) :
    test True n ∧ ¬test False n ↔ 3≤n ∧ n<10 := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) (n : Nat) :
    test f (n+1) ∧ ¬test f n ↔ f ∧ n=2 ∨ ¬f ∧ n=9 := by
  simp [test] at * <;> grind

end Talmud.WholePlotTreeThreshold
