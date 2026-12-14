import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 21b:7-9. The royal limit exempts legitimate need and counts each idle horse separately.
MODEL: Take a fixed effective-use capacity with every excess horse idle.
-/
namespace Talmud.IdleHorseExcess
open Catalog

def test (n c k : Nat) := k=n-c

theorem criterion (n c k x : Nat) (q : test n c k) (h : k>0) :
    test (n+x) c (k+x) ∧ ¬test (n+1) c k := by
  simp [test] at * <;> grind

theorem boundary (n c k x : Nat) (q : test n c k) :
    test n (c+x) 0 ↔ k≤x := by
  simp [test] at * <;> grind

end Talmud.IdleHorseExcess
