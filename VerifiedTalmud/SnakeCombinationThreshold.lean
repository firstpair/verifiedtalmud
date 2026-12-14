import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 4b:20-21. Ravina applies the combination principle to eating despite the absence of the parallel impurity inclusion.
MODEL: Take blood and flesh portions individually below a common threshold, separating their joint weight from separate liability.
-/
namespace Talmud.SnakeCombinationThreshold
open Catalog

def test (b f t : Nat) := b<t ∧ f<t ∧ t≤b+f

theorem criterion (b f t : Nat) (h : test b f t) :
    0<b ∧ 0<f ∧ (t≤2*b ∨ t≤2*f) := by
  simp [test] at * <;> grind

theorem boundary (b f t x : Nat) (h : test b f t) (k : x≤f) :
    test (b+x) (f-x) t ↔ x<t-b := by
  simp [test] at * <;> grind

end Talmud.SnakeCombinationThreshold
