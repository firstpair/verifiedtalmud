import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 83a:3-5. Rabbi Yehuda’s single count can be explained by the minimum measure instead of a shared warning.
MODEL: Fix the sequential case with separate warnings. Count two portions by comparison with an arbitrary positive unit representing an olive bulk. No other conditions vary.
-/
namespace Talmud.TwoNerveMeasures
open Catalog

def test (v : Person) (a b u n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (0<u ∧ n=(if u≤a then 1 else 0)+(if u≤b then 1 else 0))

theorem criterion (a b u n : Nat) (h : test «rabbi-yehudah-b-ilai» a b u n) :
    n=1 ↔ min a b<u ∧ u≤max a b := by
  simp [test] at * <;> grind

theorem boundary (a b u n : Nat) (h : test «rabbi-yehudah-b-ilai» a b u n) (q : a+b<2*u) :
    n≤1 ∧ (n=0 ↔ max a b<u) := by
  simp [test] at * <;> grind

end Talmud.TwoNerveMeasures
