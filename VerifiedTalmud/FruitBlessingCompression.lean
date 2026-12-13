import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 6:8:1. Rabban Gamliel requires three blessings for the listed fruit, the Sages one resembling three.
MODEL: Count independent qualifying meals under each formula, not individual pieces of fruit.
-/
namespace Talmud.FruitBlessingCompression
open Catalog

def test (v : Person) (m n : Nat) := v=«rabban-gamliel» ∧ (n=3*m)

theorem criterion (m n : Nat) (h : test «rabban-gamliel» m n) :
    n-m=2*m ∧ (n=m ↔ m=0) := by
  simp [test] at * <;> grind

theorem boundary (m n a b : Nat) (h : test «rabban-gamliel» m n) (k : test «rabban-gamliel» a b) :
    test «rabban-gamliel» (m+a) (n+b) ∧ (n≤b ↔ m≤a) := by
  simp [test] at * <;> grind

end Talmud.FruitBlessingCompression
