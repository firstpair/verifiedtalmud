import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 6:6:4. Nathan reports three prior losses and deferral in the fourth case. The discussion had compared thresholds of two and three.
MODEL: Test whether the history alone distinguishes the thresholds, without inferring causation or giving medical guidance.
-/
namespace Talmud.NathanDeferredCase
open Catalog

def test (v : Person) (threshold prior : Nat) := v=«rabbi-natan-habavli» ∧ threshold≤prior

theorem criterion (n : Nat) :
    test «rabbi-natan-habavli» 2 n ∧ ¬test «rabbi-natan-habavli» 3 n ↔ n=2 := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) (_h : 3≤n) :
    test «rabbi-natan-habavli» 2 n ∧ test «rabbi-natan-habavli» 3 n ∧ test «rabbi-natan-habavli» 3 3 := by
  simp [test] at * <;> grind

end Talmud.NathanDeferredCase
