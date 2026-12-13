import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 40a:3. Abaye distinguishes the two positions of the jug and Rava permits even the upright position by treating the liquid differently.
MODEL: Hold the reported grain and liquid fixed. Count accepted containers in a batch with u upright and i inverted containers.
-/
namespace Talmud.DryingJugOrientation
open Catalog

def test (v : Person) (u i n : Nat) := (v=«abaye» ∧ n=i) ∨ (v=«rava» ∧ n=u+i)

theorem criterion (u i n : Nat) :
    (test «rava» u i n ∧ ¬test «abaye» u i n) ↔ n=u+i ∧ 0<u := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (u i k n : Nat) (q : k≤u) (h : test «rava» u i n) :
    (test «abaye» (u-k) (i+k) n ↔ k=u) ∧ test «rava» (u-k) (i+k) n := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.DryingJugOrientation
