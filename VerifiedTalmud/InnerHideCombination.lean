import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 124b:3. Bar Padda distinguishes touching through the hide from direct successive contact.
MODEL: In the two subthreshold fragment case only, take direct contact with both to combine their measures. Measure one olive by n units.
-/
namespace Talmud.InnerHideCombination
open Catalog

def test (v : Person) (d : Prop) (x y n : Nat) := v=«bar-padda» ∧ (d ∧ x<n ∧ y<n ∧ n≤x+y)

theorem criterion (x y n : Nat) (h : x<n) :
    test «bar-padda» True x y n ↔ n-x≤y ∧ y<n := by
  simp [test] at * <;> grind

theorem boundary (x y n : Nat) (q : test «bar-padda» True x y n) :
    0<x ∧ 0<y ∧ (n≤2*x ∨ n≤2*y) := by
  simp [test] at * <;> grind

end Talmud.InnerHideCombination
