import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:1:3. Rabbi Yonah answers the tension between daily communal offerings and the need to harvest with twenty-four watches.
MODEL: Assume an ideal rotation with equal turns and one represented watch per turn. Count the other turns as free of that assignment, not necessarily available for harvest.
-/
namespace Talmud.WatchRotationBurden
open Catalog

def test (v : Person) (cycles total assigned free : Nat) := v=«rabbi-yonah» ∧ total=24*cycles ∧ assigned=cycles ∧ assigned+free=total

theorem criterion (c t a f : Nat) (h : test «rabbi-yonah» c t a f) :
    f=23*a ∧ (a<f ↔ 0<c) := by
  simp [test] at * <;> grind

theorem boundary (c t a f x y : Nat) (h : test «rabbi-yonah» c t a f) (k : test «rabbi-yonah» (c+1) x y (f+23)) :
    x=t+24 ∧ y=a+1 := by
  simp [test] at * <;> grind

end Talmud.WatchRotationBurden
